/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch008.coefficient_0616_0616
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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

theorem coefficient_0616_0616 :
    rowColumnCheck integerGrams directData pair0616 616 = true :=
  row_decoded_column integerGrams directData pair0616 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0616 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616
    pair0616 9 58 9 58 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0616.permutations pair_query0616.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0616 pair0616 616 616 84 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query0616 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 58 58 0 0 9 58 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0661 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 9 58 84 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 58 9 84 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3895
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 9 9 0 0 58 9 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3895 (by decide +kernel) )) scalar063_06)

theorem coefficient_0616_0674 :
    rowColumnCheck integerGrams directData pair0616 674 = true :=
  row_decoded_column integerGrams directData pair0616 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0674 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0616 pair0674 9 58 10 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0616.permutations
    pair_query0674.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair0674 616 674 84 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query0674 holo_map084 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 59 58 128 1 32 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0613 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1309 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 59 10 58 212 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0662 ordered_query0728 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 59 9 212 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3896 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 59 10 9 128 1 39 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3945 ordered_query0679 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1582 (by decide +kernel) )) scalar063_00)

theorem coefficient_0616_0731 :
    rowColumnCheck integerGrams directData pair0616 731 = true :=
  row_decoded_column integerGrams directData pair0616 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0731 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0616 pair0731 9 58 11 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0616.permutations
    pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair0731 616 731 84 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 60 58 136 1 22 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0614 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 60 11 58 220 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0663 ordered_query0795 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 60 9 220 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3897 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 60 11 9 136 1 29 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3946 ordered_query0746 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192 (by decide +kernel) )) scalar063_00)

theorem coefficient_0616_0787 :
    rowColumnCheck integerGrams directData pair0616 787 = true :=
  row_decoded_column integerGrams directData pair0616 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair0787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616 pair0787 9 58 12 61 0 0 0 0 0 pair_query0616.permutations pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0616 pair0787 616 787 84 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    61 58 12 2 21 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 12 58 88 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 12 61 9 88 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3898 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 12 9 12 2 7 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3947 ordered_query0813 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0616_1240 :
    rowColumnCheck integerGrams directData pair0616 1240 = true :=
  row_decoded_column integerGrams directData pair0616 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1240 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0616 pair1240 9 58 21 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0616.permutations
    pair_query1240.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair1240 616 1240 84 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query1240 holo_map084 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 64 58 10 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0624 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    64 21 58 94 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0667 ordered_query1465 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 21 64 9 94 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3907
    ordered_query4297 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 21 9 10 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3950 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0616_1535 :
    rowColumnCheck integerGrams directData pair0616 1535 = true :=
  row_decoded_column integerGrams directData pair0616 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1535 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0616 pair1535 9 58 28 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0616.permutations
    pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair1535 616 1535 84 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 65 58 42 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0631 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    65 28 58 126 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0668 ordered_query1934 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 28 65 9 126 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3914
    ordered_query4364 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 28 9 42 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3951 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0616_1781 :
    rowColumnCheck integerGrams directData pair0616 1781 = true :=
  row_decoded_column integerGrams directData pair0616 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1781 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0616 pair1781 9 58 35 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0616.permutations
    pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair1781 616 1781 84 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 66 58 40 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0638 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 66 35 58 124 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0669 ordered_query2403 First066Data.first066_mixed_map124
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 35 66 9 124 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3921 ordered_query4431 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 66 35 9 40 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3952 ordered_query2354
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0616_1828 :
    rowColumnCheck integerGrams directData pair0616 1828 = true :=
  row_decoded_column integerGrams directData pair0616 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616 pair1828 9 58 37 52 0 0 0 0 0 pair_query0616.permutations pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0616 pair1828 616 1828 84 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 52 58 77 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 52 37 58 25 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 52 9 25 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3923 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 52 37 9 77 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3938 ordered_query2488 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0616_1939 :
    rowColumnCheck integerGrams directData pair0616 1939 = true :=
  row_decoded_column integerGrams directData pair0616 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1939 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616
    pair1939 9 58 41 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0616.permutations pair_query1939.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0616 pair1939 616 1939 84 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query1939 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 53 58 73 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0644 ordered_query3609 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 53 41 58 29 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0656 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 53 9 29 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3927 ordered_query3560
    mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 53 41 9 73 3 16 13 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3939 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) )) scalar063_01)

theorem coefficient_0616_1958 :
    rowColumnCheck integerGrams directData pair0616 1958 = true :=
  row_decoded_column integerGrams directData pair0616 pair1958 1958 pair_query1958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0616 pair1958 9 58 42 47 0 0 0 0 0 pair_query0616.permutations pair_query1958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0616 pair1958 616 1958 84 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0616 pair_query1958 holo_map084 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    42 47 58 9 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 47 42 58 93 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 47 9 93 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3928 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 42 9 9 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3933 ordered_query2823 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0616_1986 :
    rowColumnCheck integerGrams directData pair0616 1986 = true :=
  row_decoded_column integerGrams directData pair0616 pair1986 1986 pair_query1986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0616 pair1986 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0616 pair1986 9 58 43 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0616.permutations
    pair_query1986.permutations (row_hnum_of_cached_queries integerGrams directData pair0616 pair1986 616 1986 84 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0616
    pair_query1986 holo_map084 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 51 58 13 3 5 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0646 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    51 43 58 89 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0654 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 51 9 89 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3929 ordered_query3426 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    51 43 9 13 3 16 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3937 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0301 (by decide +kernel) )) scalar063_02)

theorem coefficient_0617_0257 :
    rowColumnCheck integerGrams directData pair0617 257 = true :=
  row_decoded_column integerGrams directData pair0617 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617 pair0257 9 59 3 62 0 0 0 0 0 pair_query0617.permutations pair_query0257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0617 pair0257 617 257 212 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0257 holo_map212 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3
    62 59 204 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 62 3 59 24 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0260 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 62 9 24 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3956 ordered_query4163
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 3 9 204 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4015 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0617_0504 :
    rowColumnCheck integerGrams directData pair0617 504 = true :=
  row_decoded_column integerGrams directData pair0617 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0504 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0617 pair0504 9 59 7 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0617.permutations
    pair_query0504.permutations (row_hnum_of_cached_queries integerGrams directData pair0617 pair0504 617 504 212 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0617
    pair_query0504 holo_map212 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 63 59 200 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 7 59 28 3 5 4 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0666 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 63 9 28 3 9 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3960
    ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 7 9 200 2 7 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4016 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0617_0560 :
    rowColumnCheck integerGrams directData pair0617 560 = true :=
  row_decoded_column integerGrams directData pair0617 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0560 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617 pair0560 9 59 8 60 0 0 0 0 0 pair_query0617.permutations pair_query0560.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0617 pair0560 617 560 212 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0560 holo_map212 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    60 59 8 1 12 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0519 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 60 8 59 220 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0663 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 8 60 9 220 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3961 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 8 9 8 1 29 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1162 (by decide +kernel) )) scalar065_10)

theorem coefficient_0617_0617 :
    rowColumnCheck integerGrams directData pair0617 617 = true :=
  row_decoded_column integerGrams directData pair0617 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0617 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617
    pair0617 9 59 9 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0617.permutations pair_query0617.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0617 pair0617 617 617 212 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0617 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 59 59 0 0 9 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 9
    59 212 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0662 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 59 9 212 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3962
    ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 9 9 0 0 59 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3962 (by decide +kernel) )) scalar056_13)

theorem coefficient_0617_0673 :
    rowColumnCheck integerGrams directData pair0617 673 = true :=
  row_decoded_column integerGrams directData pair0617 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0673 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617
    pair0673 9 59 10 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0617.permutations pair_query0673.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0617 pair0673 617 673 212 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0673
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10 58 59 128 1 32 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0613 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    58 10 59 84 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 58 9 84 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3963 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 58 10 9 128 1 29 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1182 (by decide +kernel) )) scalar036_01)

theorem coefficient_0617_0728 :
    rowColumnCheck integerGrams directData pair0617 728 = true :=
  row_decoded_column integerGrams directData pair0617 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617 pair0728 9 59 11 57 0 0 0 0 0 pair_query0617.permutations pair_query0728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0617 pair0728 617 728 212 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0728 holo_map212 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11
    57 59 136 1 22 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 57 11 59 92 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query0796 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 11 57 9 92 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3964 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 11 9 136 1 19 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4010 ordered_query0746
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0617_0946 :
    rowColumnCheck integerGrams directData pair0617 946 = true :=
  row_decoded_column integerGrams directData pair0617 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair0946 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617
    pair0946 9 59 15 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0617.permutations pair_query0946.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0617 pair0946 617 946 212 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0617 pair_query0946
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 61 59 140 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0618 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    61 15 59 88 3 5 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0664 ordered_query1064 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 15 61 9 88 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3968
    ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 15 9 140 2 7 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4014 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0617_1912 :
    rowColumnCheck integerGrams directData pair0617 1912 = true :=
  row_decoded_column integerGrams directData pair0617 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair1912 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0617 pair1912 9 59 40 52 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0617.permutations
    pair_query1912.permutations (row_hnum_of_cached_queries integerGrams directData pair0617 pair1912 617 1912 212 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0617
    pair_query1912 holo_map212 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 52 59 205 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0643 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    52 40 59 25 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0655 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 40 52 9 25 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3993
    ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 40 9 205 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4005 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0617_1961 :
    rowColumnCheck integerGrams directData pair0617 1961 = true :=
  row_decoded_column integerGrams directData pair0617 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0617 pair1961 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0617
    pair1961 9 59 42 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0617.permutations pair_query1961.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0617 pair1961 617 1961 212 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0617 pair_query1961
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 50 59 9 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0645 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 42 59 221 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0653 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 50 9 221 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3995 ordered_query3359
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 42 9 9 2 26 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4003 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) )) scalar056_06)

theorem coefficient_0618_0193 :
    rowColumnCheck integerGrams directData pair0618 193 = true :=
  row_decoded_column integerGrams directData pair0618 pair0193 193 pair_query0193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0193 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618 pair0193 9 60 2 62 0 0 0 0 0 pair_query0618.permutations pair_query0193.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0618 pair0193 618 193 220 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0193 holo_map220 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2
    62 60 196 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 62 2 60 24 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0194 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 62 9 24 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4022 ordered_query4163
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 2 9 196 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4082 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0618_0444 :
    rowColumnCheck integerGrams directData pair0618 444 = true :=
  row_decoded_column integerGrams directData pair0618 pair0444 444 pair_query0444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0444 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618
    pair0444 9 60 6 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0618.permutations pair_query0444.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0618 pair0444 618 444 220 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0444
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 63 60 192 2 23 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 6 60 28 3 5 3 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0666 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 63 9 28 3 10 13 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4026 ordered_query4230 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 6 9 192 2 7 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) )) scalar056_06)

theorem coefficient_0618_0559 :
    rowColumnCheck integerGrams directData pair0618 559 = true :=
  row_decoded_column integerGrams directData pair0618 pair0559 559 pair_query0559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0559 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618 pair0559 9 60 8 59 0 0 0 0 0 pair_query0618.permutations pair_query0559.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0618 pair0559 618 559 220 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0559 holo_map220 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8
    59 60 8 1 12 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 59 8 60 212 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0662 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 59 9 212 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4028 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 8 9 8 1 39 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4079 ordered_query0545 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1562 (by decide +kernel) )) scalar065_10)

theorem coefficient_0618_0618 :
    rowColumnCheck integerGrams directData pair0618 618 = true :=
  row_decoded_column integerGrams directData pair0618 pair0618 618 pair_query0618.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0618 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618
    pair0618 9 60 9 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0618.permutations pair_query0618.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0618 pair0618 618 618 220 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0618 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 60 60 0 0 9 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 9
    60 220 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0663 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 60 9 220 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4029
    ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 9 9 0 0 60 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4029 (by decide +kernel) )) scalar056_13)

theorem coefficient_0618_0672 :
    rowColumnCheck integerGrams directData pair0618 672 = true :=
  row_decoded_column integerGrams directData pair0618 pair0672 672 pair_query0672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0672 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618 pair0672 9 60 10 57 0 0 0 0 0 pair_query0618.permutations pair_query0672.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0618 pair0672 618 672 220 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0672 holo_map220 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 10
    57 60 128 1 32 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0613 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 57 10 60 92 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query0730 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 10 57 9 92 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4030 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 10 9 128 1 19 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0679
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0782 (by decide +kernel) )) scalar065_10)

theorem coefficient_0618_0729 :
    rowColumnCheck integerGrams directData pair0618 729 = true :=
  row_decoded_column integerGrams directData pair0618 pair0729 729 pair_query0729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0729 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618
    pair0729 9 60 11 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0618.permutations pair_query0729.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0618 pair0729 618 729 220 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0618 pair_query0729
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 58 60 136 1 22 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0614 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    58 11 60 84 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 58 9 84 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4031 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 58 11 9 136 1 39 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4078 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1592 (by decide +kernel) )) scalar036_01)

theorem coefficient_0618_0894 :
    rowColumnCheck integerGrams directData pair0618 894 = true :=
  row_decoded_column integerGrams directData pair0618 pair0894 894 pair_query0894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair0894 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0618 pair0894 9 60 14 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0618.permutations
    pair_query0894.permutations (row_hnum_of_cached_queries integerGrams directData pair0618 pair0894 618 894 220 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0618
    pair_query0894 holo_map220 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 61 60 132 2 23 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    61 14 60 88 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0664 ordered_query0998 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 14 61 9 88 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4034
    ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 14 9 132 2 7 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4081 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0618_1885 :
    rowColumnCheck integerGrams directData pair0618 1885 = true :=
  row_decoded_column integerGrams directData pair0618 pair1885 1885 pair_query1885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair1885 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0618
    pair1885 9 60 39 52 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0618.permutations pair_query1885.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0618 pair1885 618 1885 220 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0618 pair_query1885
    holo_map220 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 52 60 197 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0642 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    52 39 60 25 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0655 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 52 9 25 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4059
    ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 39 9 197 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4072 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0618_1960 :
    rowColumnCheck integerGrams directData pair0618 1960 = true :=
  row_decoded_column integerGrams directData pair0618 pair1960 1960 pair_query1960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0618 pair1960 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0618 pair1960 9 60 42 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0618.permutations
    pair_query1960.permutations (row_hnum_of_cached_queries integerGrams directData pair0618 pair1960 618 1960 220 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0618
    pair_query1960 holo_map220 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 49 60 9 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0645 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    49 42 60 213 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0652 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 49 9 213 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4062 ordered_query3292 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    49 42 9 9 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4069 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) )) scalar056_02)

theorem coefficient_0619_0129 :
    rowColumnCheck integerGrams directData pair0619 129 = true :=
  row_decoded_column integerGrams directData pair0619 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0129 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619 pair0129 9 61 1 63 0 0 0 0 0 pair_query0619.permutations pair_query0129.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0619 pair0129 619 129 88 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0129 holo_map088 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1
    63 61 68 1 11 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 63 1 61 28 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0666 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 63 9 28 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 1 9 68 1 29 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0619_0382 :
    rowColumnCheck integerGrams directData pair0619 382 = true :=
  row_decoded_column integerGrams directData pair0619 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0382 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619
    pair0382 9 61 5 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0619.permutations pair_query0382.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0619 pair0382 619 382 88 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0382
    holo_map088 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 62 61 64 1 21 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0608 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0869 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    62 5 61 24 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 62 9 24 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4092 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 62 5 9 64 1 39 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4149 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1591 (by decide +kernel) )) scalar036_01)

theorem coefficient_0619_0619 :
    rowColumnCheck integerGrams directData pair0619 619 = true :=
  row_decoded_column integerGrams directData pair0619 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0619 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619
    pair0619 9 61 9 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0619.permutations pair_query0619.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0619 pair0619 619 619 88 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0619 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 61 61 0 0 9 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0612 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 61 9
    61 88 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0664 ordered_query0664 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 9 61 9 88 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4096
    ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 9 9 0 0 61 9 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4096 (by decide +kernel) )) scalar056_13)

theorem coefficient_0619_0784 :
    rowColumnCheck integerGrams directData pair0619 784 = true :=
  row_decoded_column integerGrams directData pair0619 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0784 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619 pair0784 9 61 12 58 0 0 0 0 0 pair_query0619.permutations pair_query0784.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0619 pair0784 619 784 88 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0784 holo_map088 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12
    58 61 12 2 21 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0615 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 58 12 61 84 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 58 9 84 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query3895 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 12 9 12 2 16 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145
    ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0619_0837 :
    rowColumnCheck integerGrams directData pair0619 837 = true :=
  row_decoded_column integerGrams directData pair0619 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619 pair0837 9 61 13 57 0 0 0 0 0 pair_query0619.permutations pair_query0837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0619 pair0837 619 837 88 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0837 holo_map088 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13
    57 61 4 1 21 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0849 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 57 13 61 92 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query0932 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 13 57 9 92 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4100 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 13 9 4 1 19 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0880 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0791 (by decide +kernel) )) scalar065_10)

theorem coefficient_0619_0893 :
    rowColumnCheck integerGrams directData pair0619 893 = true :=
  row_decoded_column integerGrams directData pair0619 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0893 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0619 pair0893 9 61 14 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0619.permutations
    pair_query0893.permutations (row_hnum_of_cached_queries integerGrams directData pair0619 pair0893 619 893 88 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0619
    pair_query0893 holo_map088 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 60 61 132 2 23 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0617 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    60 14 61 220 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0663 ordered_query0999 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 14 60 9 220 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4101 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    60 14 9 132 2 16 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4147 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0474 (by decide +kernel) )) scalar056_02)

theorem coefficient_0619_0944 :
    rowColumnCheck integerGrams directData pair0619 944 = true :=
  row_decoded_column integerGrams directData pair0619 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair0944 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619
    pair0944 9 61 15 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0619.permutations pair_query0944.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0619 pair0944 619 944 88 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0619 pair_query0944 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 59 61 140 2 22 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0618 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 59 15 61 212 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0662 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 59 9 212 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4102 ordered_query3962
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 15 9 140 2 16 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4146 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0475 (by decide +kernel) )) scalar056_06)

theorem coefficient_0619_1858 :
    rowColumnCheck integerGrams directData pair0619 1858 = true :=
  row_decoded_column integerGrams directData pair0619 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair1858 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0619 pair1858 9 61 38 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0619.permutations
    pair_query1858.permutations (row_hnum_of_cached_queries integerGrams directData pair0619 pair1858 619 1858 88 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0619
    pair_query1858 holo_map088 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 53 61 69 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0641 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    53 38 61 29 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0656 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 53 9 29 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4125
    ordered_query3560 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 38 9 69 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4140 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0619_1983 :
    rowColumnCheck integerGrams directData pair0619 1983 = true :=
  row_decoded_column integerGrams directData pair0619 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0619 pair1983 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0619
    pair1983 9 61 43 48 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0619.permutations pair_query1983.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0619 pair1983 619 1983 88 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0619 pair_query1983
    holo_map088 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 43 48 61 13 3 5 14 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0646 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    48 43 61 85 2 2 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0651 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 48 9 85 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4130
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 43 9 13 3 17 13 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4135 ordered_query2890 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0620_0058 :
    rowColumnCheck integerGrams directData pair0620 58 = true :=
  row_decoded_column integerGrams directData pair0620 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0058 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0620 pair0058 9 62 0 58 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0620.permutations
    pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair0058 620 58 24 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 58 62 76 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0603 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    58 0 62 84 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0661 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 58 9 84 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4154 ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 58 0 9 76 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4212 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_0620_0123 :
    rowColumnCheck integerGrams directData pair0620 123 = true :=
  row_decoded_column integerGrams directData pair0620 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0123 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0620 pair0123 9 62 1 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0620.permutations
    pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair0123 620 123 24 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 57 62 68 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0604 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    57 1 62 92 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0660 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 57 9 92 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4155
    ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 1 9 68 1 19 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4211 ordered_query0076 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0620_0191 :
    rowColumnCheck integerGrams directData pair0620 191 = true :=
  row_decoded_column integerGrams directData pair0620 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620 pair0191 9 62 2 60 0 0 0 0 0 pair_query0620.permutations pair_query0191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0620 pair0191 620 191 24 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query0191 holo_map024 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 60
    62 196 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0605 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 60 2 62 220 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0663 ordered_query0196 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 2 60 9 220 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4156 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 2 9 196 2 16 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4214 ordered_query0143 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_0620_0254 :
    rowColumnCheck integerGrams directData pair0620 254 = true :=
  row_decoded_column integerGrams directData pair0620 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620 pair0254 9 62 3 59 0 0 0 0 0 pair_query0620.permutations pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0620 pair0254 620 254 24 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 3 59
    62 204 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 59 3 62 212 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0662 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 59 9 212 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 3 9 204 2 16 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4213 ordered_query0210 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_0620_0381 :
    rowColumnCheck integerGrams directData pair0620 381 = true :=
  row_decoded_column integerGrams directData pair0620 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0381 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0620 pair0381 9 62 5 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0620.permutations
    pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair0381 620 381 24 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 61 62 64 1 21 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0608 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0879 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 5 62 88 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0664 ordered_query0397 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 5 61 9 88 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4159 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 61 5 9 64 1 29 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4215 ordered_query0344 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1191 (by decide +kernel) )) scalar063_00)

theorem coefficient_0620_0620 :
    rowColumnCheck integerGrams directData pair0620 620 = true :=
  row_decoded_column integerGrams directData pair0620 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0620 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620
    pair0620 9 62 9 62 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0620.permutations pair_query0620.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0620 pair0620 620 620 24 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query0620 holo_map024 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 62 62 0 0 9 62 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 9 62 24 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 62 9 24 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4163
    ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 9 9 0 0 62 9 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4216 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4163 (by decide +kernel) )) scalar063_06)

theorem coefficient_0620_0843 :
    rowColumnCheck integerGrams directData pair0620 843 = true :=
  row_decoded_column integerGrams directData pair0620 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair0843 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0620 pair0843 9 62 13 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0620.permutations
    pair_query0843.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair0843 620 843 24 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query0843 holo_map024 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 63 62 4 1 21 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0616 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0879 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    63 13 62 28 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0666 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 63 9 28 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4167
    ordered_query4230 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 13 9 4 1 29 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4217 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1191
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0620_1050 :
    rowColumnCheck integerGrams directData pair0620 1050 = true :=
  row_decoded_column integerGrams directData pair0620 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1050 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0620 pair1050 9 62 17 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0620.permutations
    pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair1050 620 1050 24 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 64 62 70 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0620 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    64 17 62 94 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0667 ordered_query1201 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 17 64 9 94 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4171
    ordered_query4297 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 17 9 70 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4218 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0620_1373 :
    rowColumnCheck integerGrams directData pair0620 1373 = true :=
  row_decoded_column integerGrams directData pair0620 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1373 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0620 pair1373 9 62 24 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0620.permutations
    pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair1373 620 1373 24 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 65 62 102 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0627 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    65 24 62 126 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0668 ordered_query1670 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 24 65 9 126 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4178
    ordered_query4364 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 24 9 102 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4219 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0620_1647 :
    rowColumnCheck integerGrams directData pair0620 1647 = true :=
  row_decoded_column integerGrams directData pair0620 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1647 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0620 pair1647 9 62 31 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0620.permutations
    pair_query1647.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair1647 620 1647 24 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query1647 holo_map024 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 31 66 62 100 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0634 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 66 31 62 124 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0669 ordered_query2139 First066Data.first066_mixed_map124
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 31 66 9 124 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4185 ordered_query4431 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 66 31 9 100 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4220 ordered_query2086
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0620_1824 :
    rowColumnCheck integerGrams directData pair0620 1824 = true :=
  row_decoded_column integerGrams directData pair0620 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1824 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620 pair1824 9 62 37 48 0 0 0 0 0 pair_query0620.permutations pair_query1824.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0620 pair1824 620 1824 24 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query1824 holo_map024 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    37 48 62 77 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0640 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 48 37 62 85 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0651 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 48 9 85 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4191 ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 37 9 77 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4202 ordered_query2488 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0620_1852 :
    rowColumnCheck integerGrams directData pair0620 1852 = true :=
  row_decoded_column integerGrams directData pair0620 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1852 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620 pair1852 9 62 38 47 0 0 0 0 0 pair_query0620.permutations pair_query1852.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0620 pair1852 620 1852 24 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query1852 holo_map024 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    38 47 62 69 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0641 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 47 38 62 93 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0650 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 47 9 93 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4192 ordered_query3158 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 38 9 69 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query2555 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0620_1883 :
    rowColumnCheck integerGrams directData pair0620 1883 = true :=
  row_decoded_column integerGrams directData pair0620 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1883 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0620 pair1883 9 62 39 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0620.permutations
    pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData pair0620 pair1883 620 1883 24 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0620
    pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 39 50 62 197 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0642 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    50 39 62 221 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0653 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 50 9 221 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4193 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    50 39 9 197 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4204 ordered_query2622 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_0620_1909 :
    rowColumnCheck integerGrams directData pair0620 1909 = true :=
  row_decoded_column integerGrams directData pair0620 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0620 pair1909 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0620
    pair1909 9 62 40 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0620.permutations pair_query1909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0620 pair1909 620 1909 24 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0620 pair_query1909 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 49 62 205 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0643 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 49 40 62 213 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0652 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 49 9 213 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4194 ordered_query3292
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 40 9 205 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4203 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0621_0127 :
    rowColumnCheck integerGrams directData pair0621 127 = true :=
  row_decoded_column integerGrams directData pair0621 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621 pair0127 9 63 1 61 0 0 0 0 0 pair_query0621.permutations pair_query0127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0621 pair0127 621 127 28 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0127 holo_map028 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 61
    63 68 1 11 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0604 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 61 1 63 88 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0664 ordered_query0130 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 1 61 9 88 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4222 ordered_query4096 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 1 9 68 1 39 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0621_0316 :
    rowColumnCheck integerGrams directData pair0621 316 = true :=
  row_decoded_column integerGrams directData pair0621 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621 pair0316 9 63 4 58 0 0 0 0 0 pair_query0621.permutations pair_query0316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0621 pair0316 621 316 28 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0316 holo_map028 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 58
    63 72 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0607 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 58 4 63 84 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0661 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 58 9 84 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query3895 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 4 9 72 2 16 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4279 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0621_0377 :
    rowColumnCheck integerGrams directData pair0621 377 = true :=
  row_decoded_column integerGrams directData pair0621 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621 pair0377 9 63 5 57 0 0 0 0 0 pair_query0621.permutations pair_query0377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0621 pair0377 621 377 28 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0377 holo_map028 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 57
    63 64 1 21 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0849 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 9 57 5 63 92 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0660 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 63 5 57 9 92 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4226 ordered_query3828 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 5 9 64 1 19 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0791 (by decide +kernel) )) scalar065_10)

theorem coefficient_0621_0441 :
    rowColumnCheck integerGrams directData pair0621 441 = true :=
  row_decoded_column integerGrams directData pair0621 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0441 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621
    pair0441 9 63 6 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0621.permutations pair_query0441.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0621 pair0441 621 441 28 3 5 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0441 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 60 63 192 2 23 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0609 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 6 63 220 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0663 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 60 9 220 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4227 ordered_query4029
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 6 9 192 2 16 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4281 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474 (by decide +kernel) )) scalar056_06)

theorem coefficient_0621_0500 :
    rowColumnCheck integerGrams directData pair0621 500 = true :=
  row_decoded_column integerGrams directData pair0621 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0500 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0621 pair0500 9 63 7 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0621.permutations
    pair_query0500.permutations (row_hnum_of_cached_queries integerGrams directData pair0621 pair0500 621 500 28 3 5 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0621
    pair_query0500 holo_map028 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 59 63 200 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0610 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    59 7 63 212 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0662 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 59 9 212 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4228 ordered_query3962 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    59 7 9 200 2 16 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4280 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0475 (by decide +kernel) )) scalar056_02)

theorem coefficient_0621_0621 :
    rowColumnCheck integerGrams directData pair0621 621 = true :=
  row_decoded_column integerGrams directData pair0621 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0621 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621
    pair0621 9 63 9 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0621.permutations pair_query0621.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0621 pair0621 621 621 28 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0621 holo_map028 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 63 63 0 0 9 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 63 9 63 28 3 5 5 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0666 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 63 9 28 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4230 ordered_query4230 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 9 9 0 0 63 9 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4230 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0621_0842 :
    rowColumnCheck integerGrams directData pair0621 842 = true :=
  row_decoded_column integerGrams directData pair0621 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0842 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621
    pair0842 9 63 13 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0621.permutations pair_query0842.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0621 pair0842 621 842 28 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0842 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 62 63 4 1 21 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0616 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0869 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 13 63 24 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0665 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 62 9 24 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4234
    ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 13 9 4 1 39 31 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1591
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0621_1856 :
    rowColumnCheck integerGrams directData pair0621 1856 = true :=
  row_decoded_column integerGrams directData pair0621 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair1856 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0621
    pair1856 9 63 38 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0621.permutations pair_query1856.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0621 pair1856 621 1856 28 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0621 pair_query1856 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 38 51 63 69 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0641 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 51 38 63 89 3 5 14 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0654 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 51 9 89 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4259 ordered_query3426
    mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 38 9 69 2 27 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4272 ordered_query2555 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) )) scalar056_06)

theorem coefficient_0621_1934 :
    rowColumnCheck integerGrams directData pair0621 1934 = true :=
  row_decoded_column integerGrams directData pair0621 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair1934 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0621 pair1934 9 63 41 48 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0621.permutations
    pair_query1934.permutations (row_hnum_of_cached_queries integerGrams directData pair0621 pair1934 621 1934 28 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0621
    pair_query1934 holo_map028 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 41 48 63 73 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0644 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    48 41 63 85 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0651 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 48 9 85 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4262
    ordered_query3225 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 41 9 73 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4269 ordered_query2756 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0622_0622 :
    rowColumnCheck integerGrams directData pair0622 622 = true :=
  row_decoded_column integerGrams directData pair0622 pair0622 622 pair_query0622.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair0622 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0622
    pair0622 9 64 9 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0622.permutations pair_query0622.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0622 pair0622 622 622 94 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0622 pair_query0622 holo_map094 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 64 64 0 0 9 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 64 9 64 94 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0667 ordered_query0667 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 9 64 9 94 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4297 ordered_query4297 mixed_map094
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 9 9 0 0 64 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4297 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0622_1048 :
    rowColumnCheck integerGrams directData pair0622 1048 = true :=
  row_decoded_column integerGrams directData pair0622 pair1048 1048 pair_query1048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair1048 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0622
    pair1048 9 64 17 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0622.permutations pair_query1048.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0622 pair1048 622 1048 94 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0622 pair_query1048 holo_map094
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 17 62 64 70 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0620 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 17 64 24 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0665 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 62 9 24 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4305
    ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 17 9 70 2 16 11 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4350 ordered_query1148 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0622_1234 :
    rowColumnCheck integerGrams directData pair0622 1234 = true :=
  row_decoded_column integerGrams directData pair0622 pair1234 1234 pair_query1234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair1234 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0622
    pair1234 9 64 21 58 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0622.permutations pair_query1234.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0622 pair1234 622 1234 94 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0622 pair_query1234 holo_map094
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 58 64 10 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0624 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 21 64 84 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0661 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 58 9 84 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4309
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 21 9 10 2 16 12 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4346 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0623_0623 :
    rowColumnCheck integerGrams directData pair0623 623 = true :=
  row_decoded_column integerGrams directData pair0623 pair0623 623 pair_query0623.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair0623 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0623
    pair0623 9 65 9 65 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0623.permutations pair_query0623.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0623 pair0623 623 623 126 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0623 pair_query0623 holo_map126 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 9 65 65 0 0 9 65 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0612
    ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0668 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 65 9 65 126 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0668 ordered_query0668 mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 9 65 9 126 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4364 ordered_query4364 mixed_map126
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 9 9 0 0 65 9 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4420 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4364 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0623_1370 :
    rowColumnCheck integerGrams directData pair0623 1370 = true :=
  row_decoded_column integerGrams directData pair0623 pair1370 1370 pair_query1370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair1370 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0623
    pair1370 9 65 24 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0623.permutations pair_query1370.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0623 pair1370 623 1370 126 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0623 pair_query1370 holo_map126
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 24 62 65 102 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0627 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 24 65 24 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0665 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 62 9 24 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4379
    ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 24 9 102 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4417 ordered_query1617 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0623_1528 :
    rowColumnCheck integerGrams directData pair0623 1528 = true :=
  row_decoded_column integerGrams directData pair0623 pair1528 1528 pair_query1528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair1528 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0623
    pair1528 9 65 28 58 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0623.permutations pair_query1528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0623 pair1528 623 1528 126 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0623 pair_query1528 holo_map126
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 58 65 42 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0631 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 58 28 65 84 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0661 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 58 9 84 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4383
    ordered_query3895 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 28 9 42 2 16 12 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4413 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
