/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch005.coefficient_2092_0332
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2092_0332 :
    rowColumnCheck integerGrams directData pair2092 332 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0332
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair0332
      48 52 5 12 0
      0 0 0 0
      pair_query2092.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair0332
        2092 332 76 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 12 52
        21 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 5 52
        89 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3228 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 12 48
        89 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3489 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 5 48
        21 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2092_0396 :
    rowColumnCheck integerGrams directData pair2092 396 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0396
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair0396
      48 52 6 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2092.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair0396
        2092 396 76 2 6 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 15 52
        149 3 10 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3222 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 6 52
        217 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 15 48
        217 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 6 48
        149 3 12 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2092_0455 :
    rowColumnCheck integerGrams directData pair2092 455 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair0455
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair0455
      48 52 7 14 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2092.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair0455
        2092 455 76 2 6 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 14 52
        157 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3223 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 14 7 52
        209 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3230 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 14 48
        209 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3491 ordered_query0986
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 7 48
        157 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2092_1007 :
    rowColumnCheck integerGrams directData pair2092 1007 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1007
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair1007
      48 52 17 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2092.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair1007
        2092 1007 76 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 21 52
        19 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3233 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 21 17 52
        95 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3237 ordered_query1191
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 17 21 48
        95 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3501 ordered_query1455
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 17 48
        19 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2092_1336 :
    rowColumnCheck integerGrams directData pair2092 1336 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1336
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair1336
      48 52 24 28 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2092.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair1336
        2092 1336 76 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 28 52
        51 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3240 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 28 24 52
        127 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3244 ordered_query1660
        mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 24 28 48
        127 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3508 ordered_query1924
        mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 24 48
        51 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2092_1616 :
    rowColumnCheck integerGrams directData pair2092 1616 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1616
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair1616
      48 52 31 35 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2092.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair1616
        2092 1616 76 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 35 52
        49 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3247 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 35 31 52
        125 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3251 ordered_query2129
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 31 35 48
        125 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3515 ordered_query2393
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 31 48
        49 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2092_1847 :
    rowColumnCheck integerGrams directData pair2092 1847 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair1847
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair1847
      48 52 38 42 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2092.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair1847
        2092 1847 76 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 42 52
        16 1 21 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3254 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 38 52
        92 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3258 ordered_query2598
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 38 42 48
        92 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3522 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 38 48
        16 1 25 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2092_2092 :
    rowColumnCheck integerGrams directData pair2092 2092 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair2092
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair2092
      48 52 48 52 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2092.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair2092
        2092 2092 76 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 52 52
        0 0 48 52 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 48 52
        76 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 52 48
        76 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 48 48
        0 0 52 48 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3532 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2092_2237 :
    rowColumnCheck integerGrams directData pair2092 2237 = true := by
  apply row_decoded_column integerGrams directData pair2092 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2092 pair2237
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2092 pair2237
      48 52 58 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2092.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2092 pair2237
        2092 2237 76 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2092 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 62 52
        1 1 21 35 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3274 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 58 52
        77 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3278 ordered_query3938
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 58 62 48
        77 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3542 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 58 48
        1 1 25 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3546 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2093_0013 :
    rowColumnCheck integerGrams directData pair2093 13 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0013
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0013
      48 53 0 13 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2093.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0013
        2093 13 72 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 13 53
        25 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3216 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 0 53
        81 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3229 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 13 48
        81 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 0 48
        25 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3564 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2093_0078 :
    rowColumnCheck integerGrams directData pair2093 78 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0078
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0078
      48 53 1 12 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2093.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0078
        2093 78 72 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 12 53
        17 1 11 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 1 53
        89 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3228 ordered_query0120
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 1 12 48
        89 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3552 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 1 48
        17 1 16 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0641 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2093_0146 :
    rowColumnCheck integerGrams directData pair2093 146 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0146
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0146
      48 53 2 15 0
      0 0 0 0
      pair_query2093.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0146
        2093 146 72 2 6 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 15 53
        145 2 19 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 2 53
        217 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 15 48
        217 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3553 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 2 48
        145 2 13 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2093_0209 :
    rowColumnCheck integerGrams directData pair2093 209 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0209
      48 53 3 14 0
      0 0 0 0
      pair_query2093.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0209
        2093 209 72 2 6 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 14 53
        153 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 14 3 53
        209 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3230 ordered_query0254
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 3 14 48
        209 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3554 ordered_query0986
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 3 48
        153 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2093_0267 :
    rowColumnCheck integerGrams directData pair2093 267 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0267
      48 53 4 9 0
      0 0 0 0
      pair_query2093.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0267
        2093 267 72 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 9 53
        29 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 4 53
        85 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3225 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 9 48
        85 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 4 48
        29 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2093_0328 :
    rowColumnCheck integerGrams directData pair2093 328 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0328
      48 53 5 8 0
      0 0 0 0
      pair_query2093.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0328
        2093 328 72 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 8 53
        21 2 11 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 5 53
        93 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 8 48
        93 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3556 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 5 48
        21 2 19 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2093_0392 :
    rowColumnCheck integerGrams directData pair2093 392 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0392
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0392
      48 53 6 11 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2093.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0392
        2093 392 72 2 6 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 11 53
        149 3 10 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3222 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 11 6 53
        221 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3227 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 11 48
        221 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3557 ordered_query0785
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 6 48
        149 3 13 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3562 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2093_0451 :
    rowColumnCheck integerGrams directData pair2093 451 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair0451
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair0451
      48 53 7 10 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2093.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair0451
        2093 451 72 2 6 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 10 53
        157 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 10 7 53
        213 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3226 ordered_query0522
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 7 10 48
        213 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3558 ordered_query0718
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 7 48
        157 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2093_1008 :
    rowColumnCheck integerGrams directData pair2093 1008 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1008
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair1008
      48 53 17 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2093.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair1008
        2093 1008 72 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 22 53
        19 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3233 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 22 17 53
        91 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3238 ordered_query1192
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 17 22 48
        91 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3568 ordered_query1522
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 17 48
        19 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3573 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2093_1337 :
    rowColumnCheck integerGrams directData pair2093 1337 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1337
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair1337
      48 53 24 29 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2093.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair1337
        2093 1337 72 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 29 53
        51 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3240 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 29 24 53
        123 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3245 ordered_query1661
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 24 29 48
        123 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3575 ordered_query1991
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 24 48
        51 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3580 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2093_1617 :
    rowColumnCheck integerGrams directData pair2093 1617 = true := by
  apply row_decoded_column integerGrams directData pair2093 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2093 pair1617
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2093 pair1617
      48 53 31 36 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2093.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2093 pair1617
        2093 1617 72 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2093 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 36 53
        49 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3247 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 36 31 53
        121 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3252 ordered_query2130
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 31 36 48
        121 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3582 ordered_query2460
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 31 48
        49 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3587 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
