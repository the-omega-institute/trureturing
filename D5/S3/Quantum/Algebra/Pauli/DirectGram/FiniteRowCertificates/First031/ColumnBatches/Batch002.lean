/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch002.coefficient_1619_1309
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1619_1309 :
    rowColumnCheck integerGrams directData pair1619 1309 = true :=
  row_decoded_column integerGrams directData pair1619 pair1309 1309 pair_query1309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1309 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1619 pair1309 31 38 23 44 0 0 0 0 0 pair_query1619.permutations pair_query1309.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1619 pair1309 1619 1309 33 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1619 pair_query1309 holo_map033 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    23 44 38 10 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 44 23 38 43 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2121 ordered_query1579 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 23 44 31 43 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2569 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 23 31 10 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2590 ordered_query1572 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1619_1582 :
    rowColumnCheck integerGrams directData pair1619 1582 = true :=
  row_decoded_column integerGrams directData pair1619 pair1582 1582 pair_query1582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1582 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1619 pair1582 31 38 30 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1619.permutations
    pair_query1582.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1582 1619 1582 33 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1582 holo_map033 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 37 38 8 1 16 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2107 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    37 30 38 41 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2114 ordered_query2048 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 30 37 31 41 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2576 ordered_query2510 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 37 30 31 8 1 17 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2583 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0686 (by decide +kernel) )) scalar063_03)

theorem coefficient_1619_1619 :
    rowColumnCheck integerGrams directData pair1619 1619 = true :=
  row_decoded_column integerGrams directData pair1619 pair1619 1619 pair_query1619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1619 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1619
    pair1619 31 38 31 38 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1619.permutations pair_query1619.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1619 pair1619 1619 1619 33 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1619 pair_query1619 holo_map033
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 38 38 0 0 31 38 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38
    31 38 33 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2115 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 31 38 31 33 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2577 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 38 31 31 0 0 38 31 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2584 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2577 (by decide +kernel) )) scalar063_06)

theorem coefficient_1619_1655 :
    rowColumnCheck integerGrams directData pair1619 1655 = true :=
  row_decoded_column integerGrams directData pair1619 pair1655 1655 pair_query1655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1655 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1619 pair1655 31 38 32 39 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1619.permutations
    pair_query1655.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1655 1619 1655 33 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1655 holo_map033 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 39 38 128 1 36 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2109 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1467 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 39 32 38 161 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2116 ordered_query2182
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 32 39 31 161 3 10 9 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2578 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 32 31 128 1 37 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query2585 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1506 (by decide +kernel) )) scalar063_00)

theorem coefficient_1619_1690 :
    rowColumnCheck integerGrams directData pair1619 1690 = true :=
  row_decoded_column integerGrams directData pair1619 pair1690 1690 pair_query1690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1690 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1619 pair1690 31 38 33 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1619.permutations
    pair_query1690.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1690 1619 1690 33 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1690 holo_map033 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 40 38 136 1 26 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2110 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 40 33 38 169 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2117 ordered_query2249
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 33 40 31 169 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2579 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 33 31 136 1 27 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query2586 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1116 (by decide +kernel) )) scalar063_00)

theorem coefficient_1619_1724 :
    rowColumnCheck integerGrams directData pair1619 1724 = true :=
  row_decoded_column integerGrams directData pair1619 pair1724 1724 pair_query1724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1724 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1619 pair1724 31 38 34 41 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1619.permutations
    pair_query1724.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1724 1619 1724 33 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1724 holo_map033 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 41 38 12 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2111 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    41 34 38 45 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2118 ordered_query2316 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 34 41 31 45 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2580
    ordered_query2778 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 34 31 12 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2587 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1619_1757 :
    rowColumnCheck integerGrams directData pair1619 1757 = true :=
  row_decoded_column integerGrams directData pair1619 pair1757 1757 pair_query1757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1757 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1619 pair1757 31 38 35 42 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1619.permutations
    pair_query1757.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1757 1619 1757 33 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1757 holo_map033 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 42 38 76 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2112 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    42 35 38 109 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2119 ordered_query2383 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 35 42 31 109 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2581
    ordered_query2845 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 35 31 76 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2588 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1619_1789 :
    rowColumnCheck integerGrams directData pair1619 1789 = true :=
  row_decoded_column integerGrams directData pair1619 pair1789 1789 pair_query1789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair1789 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1619 pair1789 31 38 36 43 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1619.permutations
    pair_query1789.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair1789 1619 1789 33 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query1789 holo_map033 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 43 38 72 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    43 36 38 105 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2120 ordered_query2450 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 36 43 31 105 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2582
    ordered_query2912 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 36 31 72 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2589 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1619_2087 :
    rowColumnCheck integerGrams directData pair1619 2087 = true :=
  row_decoded_column integerGrams directData pair1619 pair2087 2087 pair_query2087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair2087 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1619 pair2087 31 38 47 66 0 0 0 0 0 pair_query1619.permutations pair_query2087.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1619 pair2087 1619 2087 33 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1619 pair_query2087 holo_map033 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    47 66 38 57 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2124 ordered_query4460 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 66 47 38 24 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2143 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 66 31 24 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2593 ordered_query4453
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 66 47 31 57 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2612 ordered_query3180 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1619_2198 :
    rowColumnCheck integerGrams directData pair1619 2198 = true :=
  row_decoded_column integerGrams directData pair1619 pair2198 2198 pair_query2198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair2198 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1619 pair2198 31 38 54 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1619.permutations
    pair_query2198.permutations (row_hnum_of_cached_queries integerGrams directData pair1619 pair2198 1619 2198 33 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1619
    pair_query2198 holo_map033 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 54 65 38 59 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2131 ordered_query4393 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 65 54 38 26 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2142 ordered_query3656
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 54 65 31 26 3 16 12 18 (-1) 1
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2600 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 65 54 31 59 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2611 ordered_query3649 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_1619_2209 :
    rowColumnCheck integerGrams directData pair1619 2209 = true :=
  row_decoded_column integerGrams directData pair1619 pair2209 2209 pair_query2209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair2209 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1619
    pair2209 31 38 55 64 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1619.permutations pair_query2209.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1619 pair2209 1619 2209 33 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1619 pair_query2209 holo_map033
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 55 64 38 27 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2132 ordered_query4326 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 64 55 38 58 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2141 ordered_query3723 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 55 64 31 58 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2601
    ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 64 55 31 27 3 14 12
    18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2610 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1619_2213 :
    rowColumnCheck integerGrams directData pair1619 2213 = true :=
  row_decoded_column integerGrams directData pair1619 pair2213 2213 pair_query2213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1619 pair2213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1619 pair2213 31 38 56 57 0 0 0 0 0 pair_query1619.permutations pair_query2213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1619 pair2213 1619 2213 33 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1619 pair_query2213 holo_map033 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    56 57 38 25 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2133 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 56 38 56 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query3790 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 56 57 31 56 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2602 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 57 56 31 25 2 21 16 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2603 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )) scalar065_10)

theorem coefficient_1620_0241 :
    rowColumnCheck integerGrams directData pair1620 241 = true :=
  row_decoded_column integerGrams directData pair1620 pair0241 241 pair_query0241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair0241 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620 pair0241 31 39 3 46 0 0 0 0 0 pair_query1620.permutations pair_query0241.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1620 pair0241 1620 241 161 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1620 pair_query0241 holo_map161 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    3 46 39 168 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 31 46 3 39 9 2 7 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2123 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 46 31 9 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2616 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46 3 31 168 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2659 ordered_query0232
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1620_1128 :
    rowColumnCheck integerGrams directData pair1620 1128 = true :=
  row_decoded_column integerGrams directData pair1620 pair1128 1128 pair_query1128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1128 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620
    pair1128 31 39 19 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1620.permutations pair_query1128.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1620 pair1128 1620 1128 161 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1620 pair_query1128
    holo_map161 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 45 39 170 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2096 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    45 19 39 11 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2122 ordered_query1312 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 19 45 31 11 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2632
    ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 19 31 170 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2658 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1620_1435 :
    rowColumnCheck integerGrams directData pair1620 1435 = true :=
  row_decoded_column integerGrams directData pair1620 pair1435 1435 pair_query1435.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1435 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1620 pair1435 31 39 26 44 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1620.permutations
    pair_query1435.permutations (row_hnum_of_cached_queries integerGrams directData pair1620 pair1435 1620 1435 161 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1620
    pair_query1435 holo_map161 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 44 39 138 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    44 26 39 43 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2121 ordered_query1781 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 26 44 31 43 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2639
    ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 26 31 138 2 5 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2657 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1620_1585 :
    rowColumnCheck integerGrams directData pair1620 1585 = true :=
  row_decoded_column integerGrams directData pair1620 pair1585 1585 pair_query1585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1585 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620 pair1585 31 39 30 40 0 0 0 0 0 pair_query1620.permutations pair_query1585.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1620 pair1585 1620 1585 161 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1620 pair_query1585 holo_map161 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    30 40 39 8 1 16 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 40 30 39 169 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2117 ordered_query2049 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 30 40 31 169 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2643 ordered_query2711
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 30 31 8 1 27 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2653 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1086 (by decide +kernel) )) scalar065_10)

theorem coefficient_1620_1620 :
    rowColumnCheck integerGrams directData pair1620 1620 = true :=
  row_decoded_column integerGrams directData pair1620 pair1620 1620 pair_query1620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1620 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620
    pair1620 31 39 31 39 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1620.permutations pair_query1620.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1620 pair1620 1620 1620 161 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1620 pair_query1620 holo_map161
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 39 39 0 0 31 39 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39
    31 39 161 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2116 ordered_query2116 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 31 39 31 161 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query2644 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 39 39 31 31 0 0 39 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2652 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2644 (by decide +kernel) )) scalar056_13)

theorem coefficient_1620_1654 :
    rowColumnCheck integerGrams directData pair1620 1654 = true :=
  row_decoded_column integerGrams directData pair1620 pair1654 1654 pair_query1654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1654 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620
    pair1654 31 39 32 38 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1620.permutations pair_query1654.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1620 pair1654 1620 1654 161 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1620 pair_query1654
    holo_map161 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 38 39 128 1 36 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2109 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    38 32 39 33 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2183 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 32 38 31 33 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2645 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 39 38 32 31 128 1 27 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2651 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1106 (by decide +kernel) )) scalar036_01)

theorem coefficient_1620_1687 :
    rowColumnCheck integerGrams directData pair1620 1687 = true :=
  row_decoded_column integerGrams directData pair1620 pair1687 1687 pair_query1687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair1687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620 pair1687 31 39 33 37 0 0 0 0 0 pair_query1620.permutations pair_query1687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1620 pair1687 1620 1687 161 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1620 pair_query1687 holo_map161 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    33 37 39 136 1 26 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1047 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 37 33 39 41 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query2250 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 33 37 31 41 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2646 ordered_query2510
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 33 31 136 1 17 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2650 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1620_2141 :
    rowColumnCheck integerGrams directData pair1620 2141 = true :=
  row_decoded_column integerGrams directData pair1620 pair2141 2141 pair_query2141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair2141 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1620 pair2141 31 39 50 66 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1620.permutations
    pair_query2141.permutations (row_hnum_of_cached_queries integerGrams directData pair1620 pair2141 1620 2141 161 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1620
    pair_query2141 holo_map161 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 50 66 39 185 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2127 ordered_query4461 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 66 50 39 24 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2143 ordered_query3389
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 66 31 24 2 26 16 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2663 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 66 50 31 185 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2679 ordered_query3381 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1620_2216 :
    rowColumnCheck integerGrams directData pair1620 2216 = true :=
  row_decoded_column integerGrams directData pair1620 pair2216 2216 pair_query2216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1620 pair2216 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1620
    pair2216 31 39 56 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1620.permutations pair_query2216.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1620 pair2216 1620 2216 161 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1620 pair_query2216 holo_map161
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 60 39 25 2 7 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2133 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60 56 39 184 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2137 ordered_query3791 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 56 60 31 184 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2669
    ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 56 31 25 2 22 16
    28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2673 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1621_0177 :
    rowColumnCheck integerGrams directData pair1621 177 = true :=
  row_decoded_column integerGrams directData pair1621 pair0177 177 pair_query0177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair0177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621 pair0177 31 40 2 46 0 0 0 0 0 pair_query1621.permutations pair_query0177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1621 pair0177 1621 177 169 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1621 pair_query0177 holo_map169 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    2 46 40 160 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 31 46 2 40 9 2 7 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2123 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 46 31 9 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 2 31 160 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2726 ordered_query0165
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_1621_1080 :
    rowColumnCheck integerGrams directData pair1621 1080 = true :=
  row_decoded_column integerGrams directData pair1621 pair1080 1080 pair_query1080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1080 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1621 pair1080 31 40 18 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1621.permutations
    pair_query1080.permutations (row_hnum_of_cached_queries integerGrams directData pair1621 pair1080 1621 1080 169 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1621
    pair_query1080 holo_map169 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 45 40 162 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2095 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    45 18 40 11 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2122 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 18 45 31 11 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2698
    ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 18 31 162 2 5 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2725 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1621_1394 :
    rowColumnCheck integerGrams directData pair1621 1394 = true :=
  row_decoded_column integerGrams directData pair1621 pair1394 1394 pair_query1394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1394 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621
    pair1394 31 40 25 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1621.permutations pair_query1394.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1621 pair1394 1621 1394 169 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1621 pair_query1394
    holo_map169 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 44 40 130 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2102 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    44 25 40 43 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2121 ordered_query1715 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 25 44 31 43 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2705
    ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 25 31 130 2 5 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2724 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1621_1584 :
    rowColumnCheck integerGrams directData pair1621 1584 = true :=
  row_decoded_column integerGrams directData pair1621 pair1584 1584 pair_query1584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1584 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621 pair1584 31 40 30 39 0 0 0 0 0 pair_query1621.permutations pair_query1584.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1621 pair1584 1621 1584 169 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1621 pair_query1584 holo_map169 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    30 39 40 8 1 16 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0667 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 39 30 40 161 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2116 ordered_query2050 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 30 39 31 161 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2710 ordered_query2644
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 30 31 8 1 37 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2719 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1486 (by decide +kernel) )) scalar065_10)

theorem coefficient_1621_1621 :
    rowColumnCheck integerGrams directData pair1621 1621 = true :=
  row_decoded_column integerGrams directData pair1621 pair1621 1621 pair_query1621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1621 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621
    pair1621 31 40 31 40 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1621.permutations pair_query1621.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1621 pair1621 1621 1621 169 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1621 pair_query1621 holo_map169
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 40 40 0 0 31 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40
    31 40 169 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2117 ordered_query2117 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 31 40 31 169 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query2711 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 40 31 31 0 0 40 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2720 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2711 (by decide +kernel) )) scalar056_13)

theorem coefficient_1621_1653 :
    rowColumnCheck integerGrams directData pair1621 1653 = true :=
  row_decoded_column integerGrams directData pair1621 pair1653 1653 pair_query1653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1653 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621 pair1653 31 40 32 37 0 0 0 0 0 pair_query1621.permutations pair_query1653.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1621 pair1653 1621 1653 169 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1621 pair_query1653 holo_map169 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    32 37 40 128 1 36 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1447 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 37 32 40 41 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query2184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 32 37 31 41 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2712 ordered_query2510
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 32 31 128 1 17 26 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2717 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0706 (by decide +kernel) )) scalar065_10)

theorem coefficient_1621_1688 :
    rowColumnCheck integerGrams directData pair1621 1688 = true :=
  row_decoded_column integerGrams directData pair1621 pair1688 1688 pair_query1688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair1688 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621
    pair1688 31 40 33 38 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1621.permutations pair_query1688.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1621 pair1688 1621 1688 169 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1621 pair_query1688
    holo_map169 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 38 40 136 1 26 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2110 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    38 33 40 33 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 38 31 33 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2713 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 38 33 31 136 1 37 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2718 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1516 (by decide +kernel) )) scalar036_01)

theorem coefficient_1621_2124 :
    rowColumnCheck integerGrams directData pair1621 2124 = true :=
  row_decoded_column integerGrams directData pair1621 pair2124 2124 pair_query2124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair2124 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1621
    pair2124 31 40 49 66 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1621.permutations pair_query2124.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1621 pair2124 1621 2124 169 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1621 pair_query2124 holo_map169
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 49 66 40 177 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2126 ordered_query4462 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    49 40 24 2 7 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2143 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 49 66 31 24 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2729 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 66 49 31 177 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2746 ordered_query3314 First066Data.first066_mixed_map177
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_1621_2215 :
    rowColumnCheck integerGrams directData pair1621 2215 = true :=
  row_decoded_column integerGrams directData pair1621 pair2215 2215 pair_query2215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1621 pair2215 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1621 pair2215 31 40 56 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1621.permutations
    pair_query2215.permutations (row_hnum_of_cached_queries integerGrams directData pair1621 pair2215 1621 2215 169 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1621
    pair_query2215 holo_map169 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 59 40 25 2 7 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2133 ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    59 56 40 176 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2136 ordered_query3792 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 56 59 31 176 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2736 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 59 56 31 25 2 23 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2739 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) )) scalar056_02)

theorem coefficient_1622_0366 :
    rowColumnCheck integerGrams directData pair1622 366 = true :=
  row_decoded_column integerGrams directData pair1622 pair0366 366 pair_query0366.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1622 pair0366 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1622
    pair0366 31 41 5 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1622.permutations pair_query0366.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1622 pair0366 1622 366 45 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1622 pair_query0366 holo_map045
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 46 41 36 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2082 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46
    5 41 9 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2123 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 5 46 31 9 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2752
    ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 5 31 36 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2793 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) )) scalar036_00)

theorem coefficient_1622_1622 :
    rowColumnCheck integerGrams directData pair1622 1622 = true :=
  row_decoded_column integerGrams directData pair1622 pair1622 1622 pair_query1622.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1622 pair1622 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1622
    pair1622 31 41 31 41 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1622.permutations pair_query1622.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1622 pair1622 1622 1622 45 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1622 pair_query1622 holo_map045
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 41 41 0 0 31 41 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 41
    31 41 45 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2118 ordered_query2118 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 31 41 31 45 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2778
    ordered_query2778 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 31 31 0 0 41 31 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2788 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2778 (by decide +kernel) )) scalar036_04)

theorem coefficient_1622_1721 :
    rowColumnCheck integerGrams directData pair1622 1721 = true :=
  row_decoded_column integerGrams directData pair1622 pair1721 1721 pair_query1721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1622 pair1721 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1622
    pair1721 31 41 34 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1622.permutations pair_query1721.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1622 pair1721 1622 1721 45 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1622 pair_query1721 holo_map045
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 38 41 12 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2111 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 34 41 33 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2319 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 34 38 31 33 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2781
    ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 34 31 12 2 14 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2785 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1623_0604 :
    rowColumnCheck integerGrams directData pair1623 604 = true :=
  row_decoded_column integerGrams directData pair1623 pair0604 604 pair_query0604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1623 pair0604 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1623
    pair0604 31 42 9 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1623.permutations pair_query0604.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1623 pair0604 1623 604 109 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1623 pair_query0604 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 46 42 100 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2086 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46
    9 42 9 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2123 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 9 46 31 9 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2823
    ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46 9 31 100 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2860 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) )) scalar036_00)

theorem coefficient_1623_1623 :
    rowColumnCheck integerGrams directData pair1623 1623 = true :=
  row_decoded_column integerGrams directData pair1623 pair1623 1623 pair_query1623.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1623 pair1623 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1623
    pair1623 31 42 31 42 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1623.permutations pair_query1623.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1623 pair1623 1623 1623 109 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1623 pair_query1623 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 42 42 0 0 31 42 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 42
    31 42 109 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2119 ordered_query2119 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 31 42 31 109 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2845
    ordered_query2845 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 31 31 0 0 42 31 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2856 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2845 (by decide +kernel) )) scalar036_04)

theorem coefficient_1623_1753 :
    rowColumnCheck integerGrams directData pair1623 1753 = true :=
  row_decoded_column integerGrams directData pair1623 pair1753 1753 pair_query1753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1623 pair1753 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1623
    pair1753 31 42 35 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1623.permutations pair_query1753.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1623 pair1753 1623 1753 109 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1623 pair_query1753 holo_map109
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 38 42 76 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2112 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 35 42 33 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2387 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 35 38 31 33 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2849
    ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 35 31 76 2 14 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2852 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1624_0826 :
    rowColumnCheck integerGrams directData pair1624 826 = true :=
  row_decoded_column integerGrams directData pair1624 pair0826 826 pair_query0826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1624 pair0826 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1624
    pair0826 31 43 13 46 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1624.permutations pair_query0826.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1624 pair0826 1624 826 105 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1624 pair_query0826 holo_map105
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 46 43 96 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2090 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46
    13 43 9 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2123 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 46 31 9 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2894
    ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 13 31 96 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2927 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) )) scalar036_00)

theorem coefficient_1624_1624 :
    rowColumnCheck integerGrams directData pair1624 1624 = true :=
  row_decoded_column integerGrams directData pair1624 pair1624 1624 pair_query1624.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1624 pair1624 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1624
    pair1624 31 43 31 43 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1624.permutations pair_query1624.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1624 pair1624 1624 1624 105 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1624 pair_query1624 holo_map105
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 43 43 0 0 31 43 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 43
    31 43 105 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2120 ordered_query2120 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 31 43 31 105 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2912
    ordered_query2912 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 31 31 0 0 43 31 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2924 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2912 (by decide +kernel) )) scalar036_04)

theorem coefficient_1624_1784 :
    rowColumnCheck integerGrams directData pair1624 1784 = true :=
  row_decoded_column integerGrams directData pair1624 pair1784 1784 pair_query1784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1624 pair1784 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1624
    pair1784 31 43 36 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1624.permutations pair_query1784.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1624 pair1784 1624 1784 105 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1624 pair_query1784 holo_map105
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 38 43 72 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2113 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 36 43 33 2 2 7 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2115 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 36 38 31 33 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2917
    ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 36 31 72 2 14 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2919 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1625_0111 :
    rowColumnCheck integerGrams directData pair1625 111 = true :=
  row_decoded_column integerGrams directData pair1625 pair0111 111 pair_query0111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair0111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625 pair0111 31 44 1 45 0 0 0 0 0 pair_query1625.permutations pair_query0111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1625 pair0111 1625 111 43 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1625 pair_query0111 holo_map043 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1
    45 44 32 1 11 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 45 1 44 11 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2122 ordered_query0111 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 1 45 31 11 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2949 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 1 31 32 1 37 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query0098
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_1625_1032 :
    rowColumnCheck integerGrams directData pair1625 1032 = true :=
  row_decoded_column integerGrams directData pair1625 pair1032 1032 pair_query1032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1032 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625
    pair1032 31 44 17 46 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1625.permutations pair_query1032.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1625 pair1032 1625 1032 43 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1625 pair_query1032
    holo_map043 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 46 44 34 1 31 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2094 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 46 17 44 9 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2123 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 46 31 9 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2965 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    46 17 31 34 1 27 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2994 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1101 (by decide +kernel) )) scalar036_01)

theorem coefficient_1625_1303 :
    rowColumnCheck integerGrams directData pair1625 1303 = true :=
  row_decoded_column integerGrams directData pair1625 pair1303 1303 pair_query1303.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1303 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625 pair1303 31 44 23 38 0 0 0 0 0 pair_query1625.permutations pair_query1303.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1625 pair1303 1625 1303 43 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1625 pair_query1303 holo_map043 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    23 38 44 10 2 25 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 38 23 44 33 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2115 ordered_query1585 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 23 38 31 33 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2971 ordered_query2577
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 23 31 10 2 14 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2986 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_1625_1345 :
    rowColumnCheck integerGrams directData pair1625 1345 = true :=
  row_decoded_column integerGrams directData pair1625 pair1345 1345 pair_query1345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1345 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625 pair1345 31 44 24 37 0 0 0 0 0 pair_query1625.permutations pair_query1345.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1625 pair1345 1625 1345 43 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1625 pair_query1345 holo_map043 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    24 37 44 2 1 31 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 37 24 44 41 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query1652 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 24 37 31 41 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2972 ordered_query2510
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 24 31 2 1 17 21 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2985 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_1625_1390 :
    rowColumnCheck integerGrams directData pair1625 1390 = true :=
  row_decoded_column integerGrams directData pair1625 pair1390 1390 pair_query1390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1390 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625
    pair1390 31 44 25 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1625.permutations pair_query1390.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1625 pair1390 1625 1390 43 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1625 pair_query1390 holo_map043
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 40 44 130 2 27 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2102 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 25 44 169 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2117 ordered_query1719 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 25 40 31 169 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2973
    ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 25 31 130 2 14 22
    28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2988 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1625_1430 :
    rowColumnCheck integerGrams directData pair1625 1430 = true :=
  row_decoded_column integerGrams directData pair1625 pair1430 1430 pair_query1430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1430 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1625 pair1430 31 44 26 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1625.permutations
    pair_query1430.permutations (row_hnum_of_cached_queries integerGrams directData pair1625 pair1430 1625 1430 43 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1625
    pair_query1430 holo_map043 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 39 44 138 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    39 26 44 161 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2116 ordered_query1786 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 26 39 31 161 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2974 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 39 26 31 138 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2987 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_02)

theorem coefficient_1625_1625 :
    rowColumnCheck integerGrams directData pair1625 1625 = true :=
  row_decoded_column integerGrams directData pair1625 pair1625 1625 pair_query1625.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair1625 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625
    pair1625 31 44 31 44 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1625.permutations pair_query1625.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1625 pair1625 1625 1625 43 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1625 pair_query1625 holo_map043
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 44 44 0 0 31 44 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 44
    31 44 43 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2121 ordered_query2121 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 31 44 31 43 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2979
    ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 31 31 0 0 44 31 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2992 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2979 (by decide +kernel) )) scalar056_13)

theorem coefficient_1625_2105 :
    rowColumnCheck integerGrams directData pair1625 2105 = true :=
  row_decoded_column integerGrams directData pair1625 pair2105 2105 pair_query2105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair2105 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1625
    pair2105 31 44 48 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1625.permutations pair_query2105.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1625 pair2105 1625 2105 43 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1625 pair_query2105 holo_map043
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 48 65 44 49 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2125 ordered_query4399 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 65
    48 44 26 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2142 ordered_query3260 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 48 65 31 26 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2996 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 65 48 31 49 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3013 ordered_query3247 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_1625_2203 :
    rowColumnCheck integerGrams directData pair1625 2203 = true :=
  row_decoded_column integerGrams directData pair1625 pair2203 2203 pair_query2203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1625 pair2203 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1625 pair2203 31 44 55 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1625.permutations
    pair_query2203.permutations (row_hnum_of_cached_queries integerGrams directData pair1625 pair2203 1625 2203 43 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1625
    pair_query2203 holo_map043 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 55 58 44 27 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2132 ordered_query3930 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    58 55 44 48 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2135 ordered_query3729 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 55 58 31 48 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3003 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 58 55 31 27 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3006 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_1626_0110 :
    rowColumnCheck integerGrams directData pair1626 110 = true :=
  row_decoded_column integerGrams directData pair1626 pair0110 110 pair_query0110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair0110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626 pair0110 31 45 1 44 0 0 0 0 0 pair_query1626.permutations pair_query0110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1626 pair0110 1626 110 11 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1626 pair_query0110 holo_map011 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 44
    45 32 1 11 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 44 1 45 43 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2121 ordered_query0112 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 1 44 31 43 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3016 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 1 31 32 1 27 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query0098
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_1626_0974 :
    rowColumnCheck integerGrams directData pair1626 974 = true :=
  row_decoded_column integerGrams directData pair1626 pair0974 974 pair_query0974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair0974 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626 pair0974 31 45 16 38 0 0 0 0 0 pair_query1626.permutations pair_query0974.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1626 pair0974 1626 974 11 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1626 pair_query0974 holo_map011 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16
    38 45 42 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 38 16 45 33 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2115 ordered_query1117 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 16 38 31 33 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3031 ordered_query2577
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 16 31 42 2 14 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3053 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_1626_1023 :
    rowColumnCheck integerGrams directData pair1626 1023 = true :=
  row_decoded_column integerGrams directData pair1626 pair1023 1023 pair_query1023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair1023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626 pair1023 31 45 17 37 0 0 0 0 0 pair_query1626.permutations pair_query1023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1626 pair1023 1626 1023 11 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1626 pair_query1023 holo_map011 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17
    37 45 34 1 31 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 37 17 45 41 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query1184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 17 37 31 41 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3032 ordered_query2510
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 17 31 34 1 17 21 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3052 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_1626_1075 :
    rowColumnCheck integerGrams directData pair1626 1075 = true :=
  row_decoded_column integerGrams directData pair1626 pair1075 1075 pair_query1075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair1075 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1626 pair1075 31 45 18 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1626.permutations
    pair_query1075.permutations (row_hnum_of_cached_queries integerGrams directData pair1626 pair1075 1626 1075 11 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1626
    pair_query1075 holo_map011 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 40 45 162 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2095 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    40 18 45 169 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2117 ordered_query1251 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 18 40 31 169 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3033 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 40 18 31 162 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3055 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) )) scalar056_02)

theorem coefficient_1626_1122 :
    rowColumnCheck integerGrams directData pair1626 1122 = true :=
  row_decoded_column integerGrams directData pair1626 pair1122 1122 pair_query1122.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair1122 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626
    pair1122 31 45 19 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1626.permutations pair_query1122.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1626 pair1122 1626 1122 11 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1626 pair_query1122 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 39 45 170 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2096 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 19 45 161 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2116 ordered_query1318 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 19 39 31 161 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3034
    ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 19 31 170 2 14 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3054 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1626_1354 :
    rowColumnCheck integerGrams directData pair1626 1354 = true :=
  row_decoded_column integerGrams directData pair1626 pair1354 1354 pair_query1354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair1354 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626
    pair1354 31 45 24 46 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1626.permutations pair_query1354.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1626 pair1354 1626 1354 11 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1626 pair_query1354 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 46 45 2 1 31 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2101 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46
    24 45 9 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2123 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 46 31 9 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3039
    ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 24 31 2 1 27 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3061 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1101 (by decide +kernel) )) scalar036_01)

theorem coefficient_1626_1626 :
    rowColumnCheck integerGrams directData pair1626 1626 = true :=
  row_decoded_column integerGrams directData pair1626 pair1626 1626 pair_query1626.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair1626 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626
    pair1626 31 45 31 45 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1626.permutations pair_query1626.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1626 pair1626 1626 1626 11 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1626 pair_query1626 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 45 45 0 0 31 45 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 45
    31 45 11 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2122 ordered_query2122 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 31 45 31 11 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3046
    ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 31 31 0 0 45 31 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3060 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3046 (by decide +kernel) )) scalar056_13)

theorem coefficient_1626_2104 :
    rowColumnCheck integerGrams directData pair1626 2104 = true :=
  row_decoded_column integerGrams directData pair1626 pair2104 2104 pair_query2104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair2104 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1626 pair2104 31 45 48 64 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1626.permutations
    pair_query2104.permutations (row_hnum_of_cached_queries integerGrams directData pair1626 pair2104 1626 2104 11 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1626
    pair_query2104 holo_map011 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 48 64 45 49 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2125 ordered_query4333 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 64 48 45 58 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2141 ordered_query3261 First066Data.first066_mixed_map058
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 48 64 31 58 3 17 12 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3063 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 64 48 31 49 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3079 ordered_query3247
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_1626_2191 :
    rowColumnCheck integerGrams directData pair1626 2191 = true :=
  row_decoded_column integerGrams directData pair1626 pair2191 2191 pair_query2191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1626 pair2191 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1626
    pair2191 31 45 54 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1626.permutations pair_query2191.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1626 pair2191 1626 2191 11 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1626 pair_query2191 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 54 58 45 59 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2131 ordered_query3931 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58 54 45 48 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2135 ordered_query3663 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 54 58 31 48 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3069
    ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 58 54 31 59 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3073 ordered_query3649 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1627_0038 :
    rowColumnCheck integerGrams directData pair1627 38 = true :=
  row_decoded_column integerGrams directData pair1627 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0038 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1627 pair0038 31 46 0 38 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1627.permutations
    pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair0038 1627 38 9 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 38 46 40 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 38 0 46 33 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2115 ordered_query0046 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 38 31 33 2 17 11 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3082 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 38 0 31 40 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3120 ordered_query0031
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1627_0103 :
    rowColumnCheck integerGrams directData pair1627 103 = true :=
  row_decoded_column integerGrams directData pair1627 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0103 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1627 pair0103 31 46 1 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1627.permutations
    pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair0103 1627 103 9 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 37 46 32 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2078 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 37 1 46 41 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2114 ordered_query0113 First066Data.first066_mixed_map041
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 1 37 31 41 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3083 ordered_query2510 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 37 1 31 32 1 17 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3119 ordered_query0098 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681 (by decide +kernel) )) scalar063_03)

theorem coefficient_1627_0171 :
    rowColumnCheck integerGrams directData pair1627 171 = true :=
  row_decoded_column integerGrams directData pair1627 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1627 pair0171 31 46 2 40 0 0 0 0 0 pair_query1627.permutations pair_query0171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1627 pair0171 1627 171 9 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1627 pair_query0171 holo_map009 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 40
    46 160 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 40 2 46 169 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2117 ordered_query0180 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 2 40 31 169 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3084 ordered_query2711
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 40 2 31 160 2 14 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3122 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_1627_0234 :
    rowColumnCheck integerGrams directData pair1627 234 = true :=
  row_decoded_column integerGrams directData pair1627 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1627 pair0234 31 46 3 39 0 0 0 0 0 pair_query1627.permutations pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1627 pair0234 1627 234 9 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1627 pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 39
    46 168 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 39 3 46 161 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2116 ordered_query0247 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 3 39 31 161 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3085 ordered_query2644
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 39 3 31 168 2 14 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3121 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1627_0361 :
    rowColumnCheck integerGrams directData pair1627 361 = true :=
  row_decoded_column integerGrams directData pair1627 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0361 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1627 pair0361 31 46 5 41 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1627.permutations
    pair_query0361.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair0361 1627 361 9 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query0361 holo_map009 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 41 46 36 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 41 5 46 45 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2118 ordered_query0381 mixed_map045 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 5 41 31 45 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3087 ordered_query2778 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    41 5 31 36 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3123 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_1627_0600 :
    rowColumnCheck integerGrams directData pair1627 600 = true :=
  row_decoded_column integerGrams directData pair1627 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0600 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1627 pair0600 31 46 9 42 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1627.permutations
    pair_query0600.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair0600 1627 600 9 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query0600 holo_map009 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 42 46 100 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 42 9 46 109 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2119 ordered_query0649 mixed_map109 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 9 42 31 109 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3091 ordered_query2845 mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    42 9 31 100 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3124 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_1627_0823 :
    rowColumnCheck integerGrams directData pair1627 823 = true :=
  row_decoded_column integerGrams directData pair1627 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair0823 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1627 pair0823 31 46 13 43 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1627.permutations
    pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair0823 1627 823 9 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 43 46 96 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 43 13 46 105 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2120 ordered_query0917 mixed_map105 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 13 43 31 105 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3095 ordered_query2912 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    43 13 31 96 2 14 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3125 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0394 (by decide +kernel) )) scalar063_05)

theorem coefficient_1627_1030 :
    rowColumnCheck integerGrams directData pair1627 1030 = true :=
  row_decoded_column integerGrams directData pair1627 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair1030 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1627 pair1030 31 46 17 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1627.permutations
    pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair1030 1627 1030 9 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 44 46 34 1 31 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2094 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 44 17 46 43 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2121 ordered_query1185 mixed_map043
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 17 44 31 43 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3099 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 44 17 31 34 1 37 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3126 ordered_query1170
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_1627_1353 :
    rowColumnCheck integerGrams directData pair1627 1353 = true :=
  row_decoded_column integerGrams directData pair1627 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair1353 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1627 pair1353 31 46 24 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1627.permutations
    pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData pair1627 pair1353 1627 1353 9 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1627
    pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 45 46 2 1 31 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1267 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 45 24 46 11 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2122 ordered_query1654 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 24 45 31 11 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3106 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    45 24 31 2 1 37 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3127 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1501 (by decide +kernel) )) scalar063_00)

theorem coefficient_1627_1627 :
    rowColumnCheck integerGrams directData pair1627 1627 = true :=
  row_decoded_column integerGrams directData pair1627 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1627 pair1627 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1627
    pair1627 31 46 31 46 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1627.permutations pair_query1627.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1627 pair1627 1627 1627 9 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1627 pair_query1627 holo_map009
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 46 46 0 0 31 46 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46
    31 46 9 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2123 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 46 31 9 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3113
    ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 31 31 0 0 46 31 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3128 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3113 (by decide +kernel) )) scalar063_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
