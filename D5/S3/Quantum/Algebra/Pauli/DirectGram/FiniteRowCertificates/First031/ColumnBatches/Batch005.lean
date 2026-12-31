/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch005.coefficient_1616_0205
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1616_0205 :
    rowColumnCheck integerGrams directData pair1616 205 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair0205
    205 pair_query0205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair0205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair0205
      31 35 3 10 0
      0 0 0 0
      pair_query1616.permutations pair_query0205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair0205
        1616 205 76 2 4 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query0205
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 10 35
        168 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 3 35
        228 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2087 ordered_query0236
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 3 10 31
        228 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2348 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 3 31
        168 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1616_0271 :
    rowColumnCheck integerGrams directData pair1616 271 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair0271
    271 pair_query0271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair0271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair0271
      31 35 4 13 0
      0 0 0 0
      pair_query1616.permutations pair_query0271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair0271
        1616 271 76 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query0271
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 13 35
        44 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query0906
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 4 35
        96 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2090 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 13 31
        96 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 13 4 31
        44 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2358 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1616_0332 :
    rowColumnCheck integerGrams directData pair1616 332 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair0332
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair0332
      31 35 5 12 0
      0 0 0 0
      pair_query1616.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair0332
        1616 332 76 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 12 35
        36 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 5 35
        104 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2089 ordered_query0370
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 5 12 31
        104 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2350 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 5 31
        36 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1616_0396 :
    rowColumnCheck integerGrams directData pair1616 396 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair0396
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair0396
      31 35 6 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1616.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair0396
        1616 396 76 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 15 35
        164 3 10 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 6 35
        232 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 15 31
        232 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 6 31
        164 3 12 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1616_0455 :
    rowColumnCheck integerGrams directData pair1616 455 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair0455
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair0455
      31 35 7 14 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1616.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair0455
        1616 455 76 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 14 35
        172 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2084 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 7 35
        224 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2091 ordered_query0504
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 7 14 31
        224 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2352 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 7 31
        172 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2359 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1616_1007 :
    rowColumnCheck integerGrams directData pair1616 1007 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair1007
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair1007
      31 35 17 21 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1616.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair1007
        1616 1007 76 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 21 35
        34 1 31 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 21 17 35
        110 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2098 ordered_query1174
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 17 21 31
        110 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2362 ordered_query1438
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 17 31
        34 1 35 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1616_1336 :
    rowColumnCheck integerGrams directData pair1616 1336 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair1336
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair1336
      31 35 24 28 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1616.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair1336
        1616 1336 76 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 28 35
        2 1 31 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2101 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 28 24 35
        78 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2105 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 28 31
        78 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2369 ordered_query1907
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 24 31
        2 1 35 21 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1616_1616 :
    rowColumnCheck integerGrams directData pair1616 1616 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair1616
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair1616
      31 35 31 35 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1616.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair1616
        1616 1616 76 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 35 35
        0 0 31 35 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 31 35
        76 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 35 31
        76 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 31 31
        0 0 35 31 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2376 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1616_1847 :
    rowColumnCheck integerGrams directData pair1616 1847 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair1847
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair1847
      31 35 38 42 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1616.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair1847
        1616 1847 76 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 38 42 35
        33 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2115 ordered_query2849
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 42 38 35
        109 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2119 ordered_query2581
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 38 42 31
        109 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2383 ordered_query2845
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 42 38 31
        33 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2387 ordered_query2577
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1616_2092 :
    rowColumnCheck integerGrams directData pair1616 2092 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair2092
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair2092
      31 35 48 52 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1616.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair2092
        1616 2092 76 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 48 52 35
        49 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2125 ordered_query3519
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 52 48 35
        125 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2129 ordered_query3251
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 48 52 31
        125 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2393 ordered_query3515
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 52 48 31
        49 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2397 ordered_query3247
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1616_2237 :
    rowColumnCheck integerGrams directData pair1616 2237 = true := by
  apply row_decoded_column integerGrams directData pair1616 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1616 pair2237
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1616 pair2237
      31 35 58 62 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1616.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1616 pair2237
        1616 2237 76 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1616 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 58 62 35
        48 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2135 ordered_query4189
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 62 58 35
        124 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2139 ordered_query3921
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 58 62 31
        124 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2403 ordered_query4185
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 62 58 31
        48 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2407 ordered_query3917
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1617_0013 :
    rowColumnCheck integerGrams directData pair1617 13 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0013
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0013
      31 36 0 13 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1617.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0013
        1617 13 72 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 13 36
        40 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2077 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 0 36
        96 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2090 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 13 31
        96 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2412 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 0 31
        40 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2425 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1617_0078 :
    rowColumnCheck integerGrams directData pair1617 78 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0078
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0078
      31 36 1 12 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1617.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0078
        1617 78 72 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 12 36
        32 1 11 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2078 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 1 36
        104 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2089 ordered_query0103
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 1 12 31
        104 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2413 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 1 31
        32 1 16 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0641 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1617_0146 :
    rowColumnCheck integerGrams directData pair1617 146 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0146
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0146
      31 36 2 15 0
      0 0 0 0
      pair_query1617.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0146
        1617 146 72 2 4 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 2 15 36
        160 2 19 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2079 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 2 36
        232 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query0170
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 2 15 31
        232 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2414 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 2 31
        160 2 13 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query0165
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1617_0209 :
    rowColumnCheck integerGrams directData pair1617 209 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0209
      31 36 3 14 0
      0 0 0 0
      pair_query1617.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0209
        1617 209 72 2 4 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 14 36
        168 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 3 36
        224 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2091 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 14 31
        224 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2415 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 3 31
        168 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1617_0267 :
    rowColumnCheck integerGrams directData pair1617 267 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0267
      31 36 4 9 0
      0 0 0 0
      pair_query1617.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0267
        1617 267 72 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 9 36
        44 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 9 4 36
        100 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2086 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 9 31
        100 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query0634
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 4 31
        44 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2421 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1617_0328 :
    rowColumnCheck integerGrams directData pair1617 328 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0328
      31 36 5 8 0
      0 0 0 0
      pair_query1617.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0328
        1617 328 72 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 8 36
        36 2 11 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 8 5 36
        108 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2085 ordered_query0371
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 5 8 31
        108 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2417 ordered_query0567
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 5 31
        36 2 19 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1617_0392 :
    rowColumnCheck integerGrams directData pair1617 392 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0392
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0392
      31 36 6 11 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1617.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0392
        1617 392 72 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 11 36
        164 3 10 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2083 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 6 36
        236 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2088 ordered_query0438
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 6 11 31
        236 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2418 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 6 31
        164 3 13 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2423 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1617_0451 :
    rowColumnCheck integerGrams directData pair1617 451 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair0451
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair0451
      31 36 7 10 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1617.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair0451
        1617 451 72 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 10 36
        172 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2084 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 7 36
        228 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2087 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 10 31
        228 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2419 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 7 31
        172 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1617_1008 :
    rowColumnCheck integerGrams directData pair1617 1008 = true := by
  apply row_decoded_column integerGrams directData pair1617 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1617 pair1008
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1617 pair1008
      31 36 17 22 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1617.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1617 pair1008
        1617 1008 72 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1617 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 22 36
        34 1 31 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 22 17 36
        106 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2099 ordered_query1175
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 17 22 31
        106 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2429 ordered_query1505
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 17 31
        34 1 36 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1461 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
