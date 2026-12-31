/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch007.coefficient_1879_1058
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1879_1058 :
    rowColumnCheck integerGrams directData pair1879 1058 = true := by
  apply row_decoded_column integerGrams directData pair1879 pair1058
    1058 pair_query1058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1879 pair1058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1879 pair1058
      39 46 18 23 0
      0 0 0 0
      pair_query1879.permutations pair_query1058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1879 pair1058
        1879 1058 168 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1879 pair_query1058
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 23 46
        3 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 18 46
        171 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 23 39
        171 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 18 39
        3 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1879_1107 :
    rowColumnCheck integerGrams directData pair1879 1107 = true := by
  apply row_decoded_column integerGrams directData pair1879 pair1107
    1107 pair_query1107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1879 pair1107
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1879 pair1107
      39 46 19 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1879.permutations pair_query1107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1879 pair1107
        1879 1107 168 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1879 pair_query1107
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 19 24 46
        11 3 9 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2632 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 19 46
        163 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2637 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 24 39
        163 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3101 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 19 39
        11 3 13 4 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3106 ordered_query1312
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1879_1879 :
    rowColumnCheck integerGrams directData pair1879 1879 = true := by
  apply row_decoded_column integerGrams directData pair1879 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1879 pair1879
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1879 pair1879
      39 46 39 46 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1879.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1879 pair1879
        1879 1879 168 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1879 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 46 46
        0 0 39 46 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 39 46
        168 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 46 39
        168 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3121 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 39 39
        0 0 46 39 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3121 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1879_2114 :
    rowColumnCheck integerGrams directData pair1879 2114 = true := by
  apply row_decoded_column integerGrams directData pair1879 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1879 pair2114
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1879 pair2114
      39 46 49 56 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1879.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1879 pair2114
        1879 2114 168 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1879 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 56 46
        16 1 32 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2662 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 49 46
        184 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2669 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 56 39
        184 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3131 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 49 39
        16 1 39 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1582 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1879_2249 :
    rowColumnCheck integerGrams directData pair1879 2249 = true := by
  apply row_decoded_column integerGrams directData pair1879 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1879 pair2249
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1879 pair2249
      39 46 59 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1879.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1879 pair2249
        1879 2249 168 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1879 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 66 46
        17 1 22 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2672 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 59 46
        185 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2679 ordered_query3999
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 59 66 39
        185 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3141 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 59 39
        17 1 29 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1880_0059 :
    rowColumnCheck integerGrams directData pair1880 59 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0059
    59 pair_query0059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0059
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0059
      39 47 0 59 0
      0 0 0 0
      pair_query1880.permutations pair_query0059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0059
        1880 59 152 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0059
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 59 47
        137 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2613 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 0 47
        17 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 59 39
        17 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 0 39
        137 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_0126 :
    rowColumnCheck integerGrams directData pair1880 126 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0126
    126 pair_query0126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0126
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0126
      39 47 1 60 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1880.permutations pair_query0126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0126
        1880 126 152 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0126
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 60 47
        129 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 1 47
        25 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 60 39
        25 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 1 39
        129 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1880_0188 :
    rowColumnCheck integerGrams directData pair1880 188 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0188
    188 pair_query0188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0188
      39 47 2 57 0
      0 0 0 0
      pair_query1880.permutations pair_query0188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0188
        1880 188 152 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0188
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 57 47
        1 1 12 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 2 47
        153 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 57 39
        153 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 2 39
        1 1 20 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_0253 :
    rowColumnCheck integerGrams directData pair1880 253 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0253
    253 pair_query0253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0253
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0253
      39 47 3 58 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1880.permutations pair_query0253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0253
        1880 253 152 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0253
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 58 47
        9 2 18 25 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2616 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 3 47
        145 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2671 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 58 39
        145 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 3 39
        9 2 20 9 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3207 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1880_0442 :
    rowColumnCheck integerGrams directData pair1880 442 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0442
    442 pair_query0442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0442
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0442
      39 47 6 61 0
      0 0 0 0
      pair_query1880.permutations pair_query0442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0442
        1880 442 152 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0442
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 61 47
        5 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 6 47
        157 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 61 39
        157 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 6 39
        5 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_0677 :
    rowColumnCheck integerGrams directData pair1880 677 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0677
    677 pair_query0677.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0677
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0677
      39 47 10 62 0
      0 0 0 0
      pair_query1880.permutations pair_query0677.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0677
        1880 677 152 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0677
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 62 47
        69 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 10 47
        221 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 62 39
        221 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 10 39
        69 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_0896 :
    rowColumnCheck integerGrams directData pair1880 896 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair0896
    896 pair_query0896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair0896
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair0896
      39 47 14 63 0
      0 0 0 0
      pair_query1880.permutations pair_query0896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair0896
        1880 896 152 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query0896
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 63 47
        65 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 14 47
        217 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 63 39
        217 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 14 39
        65 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_1099 :
    rowColumnCheck integerGrams directData pair1880 1099 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1099
    1099 pair_query1099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1099
      39 47 18 64 0
      0 0 0 0
      pair_query1880.permutations pair_query1099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1099
        1880 1099 152 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1099
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 64 47
        3 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 64 18 47
        155 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2677 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 64 39
        155 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3167 ordered_query4327
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 18 39
        3 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_1415 :
    rowColumnCheck integerGrams directData pair1880 1415 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1415
    1415 pair_query1415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1415
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1415
      39 47 25 65 0
      0 0 0 0
      pair_query1880.permutations pair_query1415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1415
        1880 1415 152 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1415
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 65 47
        35 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2638 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 65 25 47
        187 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2678 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 65 39
        187 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query4394
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 25 39
        35 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_1682 :
    rowColumnCheck integerGrams directData pair1880 1682 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1682
    1682 pair_query1682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1682
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1682
      39 47 32 66 0
      0 0 0 0
      pair_query1880.permutations pair_query1682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1682
        1880 1682 152 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1682
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 66 47
        33 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2645 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 32 47
        185 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2679 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 66 39
        185 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 32 39
        33 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_1825 :
    rowColumnCheck integerGrams directData pair1880 1825 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1825
    1825 pair_query1825.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1825
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1825
      39 47 37 49 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1880.permutations pair_query1825.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1825
        1880 1825 152 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1825
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 49 47
        136 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 37 47
        16 1 32 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2662 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 49 39
        16 1 20 22 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 37 39
        136 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1880_1855 :
    rowColumnCheck integerGrams directData pair1880 1855 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1855
    1855 pair_query1855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1855
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1855
      39 47 38 50 0
      0 0 0 0
      pair_query1880.permutations pair_query1855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1855
        1880 1855 152 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1855
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 50 47
        128 1 27 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 38 47
        24 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2663 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 50 39
        24 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 38 39
        128 1 8 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1880_1880 :
    rowColumnCheck integerGrams directData pair1880 1880 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1880
    1880 pair_query1880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1880
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1880
      39 47 39 47 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1880.permutations pair_query1880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1880
        1880 1880 152 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1880
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 47 47
        0 0 39 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2652 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 39 47
        152 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 47 39
        152 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 39 39
        0 0 47 39 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3188 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1880_1908 :
    rowColumnCheck integerGrams directData pair1880 1908 = true := by
  apply row_decoded_column integerGrams directData pair1880 pair1908
    1908 pair_query1908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1880 pair1908
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1880 pair1908
      39 47 40 48 0
      0 0 0 0
      pair_query1880.permutations pair_query1908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1880 pair1908
        1880 1908 152 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1880 pair_query1908
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 48 47
        8 1 27 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 40 47
        144 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 48 39
        144 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 40 39
        8 1 8 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
