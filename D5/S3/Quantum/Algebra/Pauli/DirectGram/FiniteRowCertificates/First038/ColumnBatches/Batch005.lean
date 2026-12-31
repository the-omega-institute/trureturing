/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch005.coefficient_1847_0332
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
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

theorem coefficient_1847_0332 :
    rowColumnCheck integerGrams directData pair1847 332 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0332
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0332
      38 42 5 12 0
      0 0 0 0
      pair_query1847.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0332
        1847 332 76 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 12 42
        5 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 5 42
        73 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 12 38
        73 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2819 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 5 38
        5 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1847_0396 :
    rowColumnCheck integerGrams directData pair1847 396 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0396
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0396
      38 42 6 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1847.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0396
        1847 396 76 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 15 42
        133 3 10 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 6 42
        201 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 15 38
        201 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 6 38
        133 3 12 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1847_0455 :
    rowColumnCheck integerGrams directData pair1847 455 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0455
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0455
      38 42 7 14 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1847.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0455
        1847 455 76 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 14 42
        141 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 7 42
        193 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2560 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 14 38
        193 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2821 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 7 38
        141 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2828 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1847_1007 :
    rowColumnCheck integerGrams directData pair1847 1007 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair1007
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair1007
      38 42 17 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1847.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair1007
        1847 1007 76 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 21 42
        3 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 21 17 42
        79 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2567 ordered_query1181
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 17 21 38
        79 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2831 ordered_query1445
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 17 38
        3 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2835 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1847_1336 :
    rowColumnCheck integerGrams directData pair1847 1336 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair1336
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair1336
      38 42 24 28 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1847.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair1336
        1847 1336 76 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 28 42
        35 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 28 24 42
        111 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2574 ordered_query1650
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 24 28 38
        111 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2838 ordered_query1914
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 24 38
        35 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2842 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1847_1616 :
    rowColumnCheck integerGrams directData pair1847 1616 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair1616
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair1616
      38 42 31 35 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1847.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair1616
        1847 1616 76 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 35 42
        33 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 35 31 42
        109 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2581 ordered_query2119
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 31 35 38
        109 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2845 ordered_query2383
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 31 38
        33 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2849 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1847_1847 :
    rowColumnCheck integerGrams directData pair1847 1847 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair1847
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair1847
      38 42 38 42 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1847.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair1847
        1847 1847 76 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 42 42
        0 0 38 42 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 38 42
        76 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 42 38
        76 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 38 38
        0 0 42 38 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2852 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1847_2092 :
    rowColumnCheck integerGrams directData pair1847 2092 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair2092
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair2092
      38 42 48 52 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1847.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair2092
        1847 2092 76 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 52 42
        16 1 31 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2594 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 52 48 42
        92 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2598 ordered_query3258
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 48 52 38
        92 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2862 ordered_query3522
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 48 38
        16 1 35 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2866 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1847_2237 :
    rowColumnCheck integerGrams directData pair1847 2237 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair2237
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair2237
      38 42 58 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1847.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair2237
        1847 2237 76 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 62 42
        17 1 21 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2604 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 62 58 42
        93 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2608 ordered_query3928
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 58 62 38
        93 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2872 ordered_query4192
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 58 38
        17 1 25 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1848_0013 :
    rowColumnCheck integerGrams directData pair1848 13 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0013
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0013
      38 43 0 13 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1848.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0013
        1848 13 72 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 13 43
        9 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 0 43
        65 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 13 38
        65 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2881 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 0 38
        9 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2894 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1848_0078 :
    rowColumnCheck integerGrams directData pair1848 78 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0078
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0078
      38 43 1 12 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1848.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0078
        1848 78 72 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 12 43
        1 1 11 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 1 43
        73 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2558 ordered_query0110
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 1 12 38
        73 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2882 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 1 38
        1 1 16 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2893 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0641 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1848_0146 :
    rowColumnCheck integerGrams directData pair1848 146 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0146
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0146
      38 43 2 15 0
      0 0 0 0
      pair_query1848.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0146
        1848 146 72 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 15 43
        129 2 19 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 2 43
        201 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 15 38
        201 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2883 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 2 38
        129 2 13 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1848_0209 :
    rowColumnCheck integerGrams directData pair1848 209 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0209
      38 43 3 14 0
      0 0 0 0
      pair_query1848.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0209
        1848 209 72 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 14 43
        137 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 3 43
        193 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2560 ordered_query0244
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 3 14 38
        193 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2884 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 3 38
        137 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1848_0267 :
    rowColumnCheck integerGrams directData pair1848 267 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0267
      38 43 4 9 0
      0 0 0 0
      pair_query1848.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0267
        1848 267 72 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 9 43
        13 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 4 43
        69 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 9 38
        69 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 4 38
        13 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2890 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1848_0328 :
    rowColumnCheck integerGrams directData pair1848 328 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0328
      38 43 5 8 0
      0 0 0 0
      pair_query1848.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0328
        1848 328 72 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 8 43
        5 2 11 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 5 43
        77 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0378
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 5 8 38
        77 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2886 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 5 38
        5 2 19 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1848_0392 :
    rowColumnCheck integerGrams directData pair1848 392 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0392
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0392
      38 43 6 11 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1848.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0392
        1848 392 72 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 11 43
        133 3 10 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2552 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 6 43
        205 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 11 38
        205 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2887 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 6 38
        133 3 13 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2892 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1848_0451 :
    rowColumnCheck integerGrams directData pair1848 451 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair0451
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair0451
      38 43 7 10 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1848.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair0451
        1848 451 72 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 10 43
        141 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 7 43
        197 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2556 ordered_query0512
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 7 10 38
        197 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2888 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 7 38
        141 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1848_1008 :
    rowColumnCheck integerGrams directData pair1848 1008 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair1008
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair1008
      38 43 17 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1848.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair1008
        1848 1008 72 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 22 43
        3 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 22 17 43
        75 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2568 ordered_query1182
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 17 22 38
        75 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2898 ordered_query1512
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 17 38
        3 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2903 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1848_1337 :
    rowColumnCheck integerGrams directData pair1848 1337 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair1337
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair1337
      38 43 24 29 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1848.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair1337
        1848 1337 72 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 29 43
        35 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1986
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 29 24 43
        107 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2575 ordered_query1651
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 24 29 38
        107 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2905 ordered_query1981
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 29 24 38
        35 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2910 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1848_1617 :
    rowColumnCheck integerGrams directData pair1848 1617 = true := by
  apply row_decoded_column integerGrams directData pair1848 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1848 pair1617
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1848 pair1617
      38 43 31 36 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1848.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1848 pair1617
        1848 1617 72 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1848 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 36 43
        33 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 36 31 43
        105 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2582 ordered_query2120
        mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 31 36 38
        105 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2912 ordered_query2450
        mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 31 38
        33 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2917 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
