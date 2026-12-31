/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch005.coefficient_1249_0413
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1249_0413 :
    rowColumnCheck integerGrams directData pair1249 413 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0413
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair0413
      22 28 6 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1249.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair0413
        1249 413 36 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 32 28
        206 3 13 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 6 28
        234 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 32 22
        234 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 6 22
        206 3 15 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1249_0474 :
    rowColumnCheck integerGrams directData pair1249 474 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0474
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair0474
      22 28 7 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1249.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair0474
        1249 474 36 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 33 28
        198 3 13 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1481 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 7 28
        226 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query0497
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 7 33 22
        226 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1883 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 7 22
        198 3 15 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1909 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1249_0536 :
    rowColumnCheck integerGrams directData pair1249 536 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair0536
      22 28 8 36 0
      0 0 0 0
      pair_query1249.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair0536
        1249 536 36 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 36 28
        6 2 19 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 8 28
        34 1 26 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 36 22
        34 1 15 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1884 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 8 22
        6 2 22 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1912 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1249_0761 :
    rowColumnCheck integerGrams directData pair1249 761 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair0761
      22 28 12 35 0
      0 0 0 0
      pair_query1249.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair0761
        1249 761 36 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 35 28
        2 1 16 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 12 28
        38 2 23 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 35 22
        38 2 18 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 12 22
        2 1 25 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1006 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1249_0963 :
    rowColumnCheck integerGrams directData pair1249 963 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair0963
      22 28 16 27 0
      0 0 0 0
      pair_query1249.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair0963
        1249 963 36 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 27 28
        64 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 16 28
        100 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 27 22
        100 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1892 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 16 22
        64 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1249_1153 :
    rowColumnCheck integerGrams directData pair1249 1153 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair1153
      22 28 20 23 0
      0 0 0 0
      pair_query1249.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair1153
        1249 1153 36 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 23 28
        68 1 34 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 20 28
        96 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 23 22
        96 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1896 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 20 22
        68 1 15 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1249_1205 :
    rowColumnCheck integerGrams directData pair1249 1205 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1205
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair1205
      22 28 21 29 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1249.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair1205
        1249 1205 36 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 29 28
        4 1 34 35 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 21 28
        32 1 36 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 29 22
        32 1 25 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1897 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 21 22
        4 1 25 24 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1905 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1024 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1249_1249 :
    rowColumnCheck integerGrams directData pair1249 1249 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1249
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair1249
      22 28 22 28 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1249.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair1249
        1249 1249 36 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 28 28
        0 0 22 28 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 22 28
        36 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 28 22
        36 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 22 22
        0 0 28 22 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1898 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1249_1932 :
    rowColumnCheck integerGrams directData pair1249 1932 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair1932
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair1932
      22 28 41 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1249.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair1932
        1249 1932 36 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 46 28
        71 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1515 ordered_query3110
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 41 28
        99 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1520 ordered_query2775
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 41 46 22
        99 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1917 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 46 41 22
        71 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1922 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1249_2147 :
    rowColumnCheck integerGrams directData pair1249 2147 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair2147
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair2147
      22 28 51 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1249.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair2147
        1249 2147 36 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 56 28
        87 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3780
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 51 28
        115 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query3445
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 51 56 22
        115 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1927 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 56 51 22
        87 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1932 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1249_2262 :
    rowColumnCheck integerGrams directData pair1249 2262 = true := by
  apply row_decoded_column integerGrams directData pair1249 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1249 pair2262
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1249 pair2262
      22 28 61 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1249.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1249 pair2262
        1249 2262 36 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1249 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 66 28
        86 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query4450
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 61 28
        114 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query4115
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 61 66 22
        114 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1937 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 66 61 22
        86 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1942 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1250_0030 :
    rowColumnCheck integerGrams directData pair1250 30 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0030
      22 29 0 30 0
      0 0 0 0
      pair_query1250.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0030
        1250 30 32 1 16 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 30 29
        66 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 0 29
        98 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 30 22
        98 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 0 22
        66 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0097 :
    rowColumnCheck integerGrams directData pair1250 97 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0097
      22 29 1 31 0
      0 0 0 0
      pair_query1250.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0097
        1250 97 32 1 16 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 31 29
        74 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 1 29
        106 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 31 22
        106 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1944 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 1 22
        74 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1974 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0163 :
    rowColumnCheck integerGrams directData pair1250 163 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0163
      22 29 2 32 0
      0 0 0 0
      pair_query1250.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0163
        1250 163 32 1 16 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 32 29
        202 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 2 29
        234 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 32 22
        234 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 2 22
        202 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1975 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0228 :
    rowColumnCheck integerGrams directData pair1250 228 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0228
      22 29 3 33 0
      0 0 0 0
      pair_query1250.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0228
        1250 228 32 1 16 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 33 29
        194 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1477 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 3 29
        226 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query0230
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 3 33 22
        226 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1946 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 3 22
        194 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1976 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0292 :
    rowColumnCheck integerGrams directData pair1250 292 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0292
      22 29 4 34 0
      0 0 0 0
      pair_query1250.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0292
        1250 292 32 1 16 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 34 29
        70 2 19 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 4 29
        102 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 34 22
        102 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 4 22
        70 2 23 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0535 :
    rowColumnCheck integerGrams directData pair1250 535 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0535
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0535
      22 29 8 35 0
      0 0 0 0
      pair_query1250.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0535
        1250 535 32 1 16 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 35 29
        6 2 19 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 8 29
        38 2 23 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 35 22
        38 2 19 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 8 22
        6 2 23 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0762 :
    rowColumnCheck integerGrams directData pair1250 762 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0762
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0762
      22 29 12 36 0
      0 0 0 0
      pair_query1250.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0762
        1250 762 32 1 16 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 36 29
        2 1 16 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 12 29
        34 1 26 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 36 22
        34 1 16 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 12 22
        2 1 26 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1046 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1250_0959 :
    rowColumnCheck integerGrams directData pair1250 959 = true := by
  apply row_decoded_column integerGrams directData pair1250 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1250 pair0959
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1250 pair0959
      22 29 16 23 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1250.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1250 pair0959
        1250 959 32 1 16 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1250 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 23 29
        64 1 14 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 16 29
        96 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 23 22
        96 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 16 22
        64 1 15 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0604 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
