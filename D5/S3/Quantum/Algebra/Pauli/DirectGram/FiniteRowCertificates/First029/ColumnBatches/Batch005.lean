/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch005.coefficient_1543_0399
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1543_0399 :
    rowColumnCheck integerGrams directData pair1543 399 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0399
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair0399
      29 35 6 18 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1543.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair0399
        1543 399 6 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 18 35
        238 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1949 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 6 35
        232 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 18 29
        232 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 6 29
        238 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2363 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1543_0460 :
    rowColumnCheck integerGrams directData pair1543 460 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0460
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair0460
      29 35 7 19 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1543.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair0460
        1543 460 6 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 7 19 35
        230 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1950 ordered_query1308
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 19 7 35
        224 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1962 ordered_query0504
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 7 19 29
        224 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2352 ordered_query1302
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 19 7 29
        230 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2364 ordered_query0498
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1543_0522 :
    rowColumnCheck integerGrams directData pair1543 522 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair0522
      29 35 8 22 0
      0 0 0 0
      pair_query1543.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair0522
        1543 522 6 2 13 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 22 35
        38 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 8 35
        32 1 26 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 22 29
        32 1 15 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 8 29
        38 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2367 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1543_0747 :
    rowColumnCheck integerGrams directData pair1543 747 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair0747
      29 35 12 21 0
      0 0 0 0
      pair_query1543.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair0747
        1543 747 6 2 13 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 21 35
        34 1 16 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 12 35
        36 2 23 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 21 29
        36 2 18 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 12 29
        34 1 35 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1406 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1543_1299 :
    rowColumnCheck integerGrams directData pair1543 1299 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair1299
      29 35 23 34 0
      0 0 0 0
      pair_query1543.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair1299
        1543 1299 6 2 13 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 34 35
        64 1 15 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 23 35
        70 2 23 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 34 29
        70 2 25 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 23 29
        64 1 26 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1045 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1543_1461 :
    rowColumnCheck integerGrams directData pair1543 1461 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair1461
      29 35 27 30 0
      0 0 0 0
      pair_query1543.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair1461
        1543 1461 6 2 13 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 30 35
        68 1 35 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 27 35
        66 2 21 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 30 29
        66 2 26 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 27 29
        68 1 16 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0665 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1543_1506 :
    rowColumnCheck integerGrams directData pair1543 1506 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1506
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair1506
      29 35 28 36 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1543.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair1506
        1543 1506 6 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 36 35
        4 1 35 36 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1971 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 28 35
        2 1 26 25 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1979 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 36 29
        2 1 35 36 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2373 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 28 29
        4 1 26 25 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2381 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1065 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1543_1543 :
    rowColumnCheck integerGrams directData pair1543 1543 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1543
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair1543
      29 35 29 35 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1543.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair1543
        1543 1543 6 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 35 35
        0 0 29 35 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 29 35
        6 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 35 29
        6 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 29 29
        0 0 35 29 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2374 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1543_1930 :
    rowColumnCheck integerGrams directData pair1543 1930 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair1930
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair1930
      29 35 41 44 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1543.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair1930
        1543 1930 6 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 41 44 35
        103 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1984 ordered_query2983
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 44 41 35
        97 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1987 ordered_query2782
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 41 44 29
        97 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2386 ordered_query2977
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 44 41 29
        103 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2389 ordered_query2776
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1543_2145 :
    rowColumnCheck integerGrams directData pair1543 2145 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair2145
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair2145
      29 35 51 54 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1543.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair2145
        1543 2145 6 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 54 35
        119 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1994 ordered_query3653
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 54 51 35
        113 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1997 ordered_query3452
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 51 54 29
        113 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2396 ordered_query3647
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 54 51 29
        119 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2399 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1543_2260 :
    rowColumnCheck integerGrams directData pair1543 2260 = true := by
  apply row_decoded_column integerGrams directData pair1543 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1543 pair2260
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1543 pair2260
      29 35 61 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1543.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1543 pair2260
        1543 2260 6 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1543 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 64 35
        118 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2004 ordered_query4323
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 64 61 35
        112 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2007 ordered_query4122
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 61 64 29
        112 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2406 ordered_query4317
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 64 61 29
        118 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2409 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1544_0016 :
    rowColumnCheck integerGrams directData pair1544 16 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0016
      29 36 0 16 0
      0 0 0 0
      pair_query1544.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0016
        1544 16 2 1 16 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 16 36
        98 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 0 36
        96 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 16 29
        96 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2412 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 0 29
        98 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0083 :
    rowColumnCheck integerGrams directData pair1544 83 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0083
      29 36 1 17 0
      0 0 0 0
      pair_query1544.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0083
        1544 83 2 1 16 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 17 36
        106 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1944 ordered_query1175
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 17 1 36
        104 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1960 ordered_query0103
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 1 17 29
        104 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2413 ordered_query1168
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 17 1 29
        106 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2429 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0149 :
    rowColumnCheck integerGrams directData pair1544 149 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0149
      29 36 2 18 0
      0 0 0 0
      pair_query1544.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0149
        1544 149 2 1 16 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 18 36
        234 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 2 36
        232 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query0170
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 2 18 29
        232 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2414 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 2 29
        234 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2430 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0214 :
    rowColumnCheck integerGrams directData pair1544 214 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0214
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0214
      29 36 3 19 0
      0 0 0 0
      pair_query1544.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0214
        1544 214 2 1 16 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 3 19 36
        226 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1946 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 19 3 36
        224 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1962 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 19 29
        224 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2415 ordered_query1302
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 3 29
        226 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query0230
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0278 :
    rowColumnCheck integerGrams directData pair1544 278 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0278
      29 36 4 20 0
      0 0 0 0
      pair_query1544.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0278
        1544 278 2 1 16 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 20 36
        102 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 4 36
        100 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 20 29
        100 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 4 29
        102 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2432 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0521 :
    rowColumnCheck integerGrams directData pair1544 521 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0521
      29 36 8 21 0
      0 0 0 0
      pair_query1544.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0521
        1544 521 2 1 16 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 21 36
        38 2 19 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 8 36
        36 2 23 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 21 29
        36 2 19 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 8 29
        38 2 27 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_0748 :
    rowColumnCheck integerGrams directData pair1544 748 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair0748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair0748
      29 36 12 22 0
      0 0 0 0
      pair_query1544.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair0748
        1544 748 2 1 16 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 22 36
        34 1 16 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 12 36
        32 1 26 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 22 29
        32 1 16 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 12 29
        34 1 36 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1446 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1544_1295 :
    rowColumnCheck integerGrams directData pair1544 1295 = true := by
  apply row_decoded_column integerGrams directData pair1544 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1544 pair1295
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1544 pair1295
      29 36 23 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1544.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1544 pair1295
        1544 1295 2 1 16 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1544 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 30 36
        64 1 15 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1966 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 23 36
        66 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1973 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 30 29
        66 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2435 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 23 29
        64 1 16 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2442 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0645 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
