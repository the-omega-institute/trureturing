/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch009.coefficient_1255_0753
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1255_0753 :
    rowColumnCheck integerGrams directData pair1255 753 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0753
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair0753
      22 34 12 27 0
      0 0 0 0
      pair_query1255.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair0753
        1255 753 102 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 27 34
        2 1 16 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 12 34
        100 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1501 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 27 22
        100 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2290 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 12 22
        2 1 34 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1255_0971 :
    rowColumnCheck integerGrams directData pair1255 971 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair0971
    971 pair_query0971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0971
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair0971
      22 34 16 35 0
      0 0 0 0
      pair_query1255.permutations pair_query0971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair0971
        1255 971 102 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0971
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 35 34
        64 1 14 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 16 34
        38 2 23 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 35 22
        38 2 25 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 16 22
        64 1 36 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2313 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1255_1166 :
    rowColumnCheck integerGrams directData pair1255 1166 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair1166
    1166 pair_query1166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1166
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair1166
      22 34 20 36 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1255.permutations pair_query1166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair1166
        1255 1166 102 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1166
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 36 34
        68 1 34 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1494 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 20 34
        34 1 26 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1510 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 36 22
        34 1 34 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 20 22
        68 1 26 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2314 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1255_1206 :
    rowColumnCheck integerGrams directData pair1255 1206 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair1206
    1206 pair_query1206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair1206
      22 34 21 30 0
      0 0 0 0
      pair_query1255.permutations pair_query1206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair1206
        1255 1206 102 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1206
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 30 34
        4 1 34 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 21 34
        98 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 30 22
        98 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 21 22
        4 1 16 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1255_1255 :
    rowColumnCheck integerGrams directData pair1255 1255 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair1255
    1255 pair_query1255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1255
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair1255
      22 34 22 34 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1255.permutations pair_query1255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair1255
        1255 1255 102 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1255
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 34 34
        0 0 22 34 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 22 34
        102 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 34 22
        102 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 22 22
        0 0 34 22 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2300 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1255_1956 :
    rowColumnCheck integerGrams directData pair1255 1956 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair1956
    1956 pair_query1956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1956
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair1956
      22 34 42 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1255.permutations pair_query1956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair1956
        1255 1956 102 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1956
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 45 34
        7 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1516 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 45 42 34
        97 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1519 ordered_query2848
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 42 45 22
        97 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2320 ordered_query3037
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 42 22
        7 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2323 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1255_2161 :
    rowColumnCheck integerGrams directData pair1255 2161 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair2161
    2161 pair_query2161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair2161
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair2161
      22 34 52 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1255.permutations pair_query2161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair2161
        1255 2161 102 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query2161
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 55 34
        23 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1526 ordered_query3719
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 55 52 34
        113 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1529 ordered_query3518
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 52 55 22
        113 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2330 ordered_query3707
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 55 52 22
        23 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2333 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1255_2266 :
    rowColumnCheck integerGrams directData pair1255 2266 = true := by
  apply row_decoded_column integerGrams directData pair1255 pair2266
    2266 pair_query2266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair2266
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1255 pair2266
      22 34 62 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1255.permutations pair_query2266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1255 pair2266
        1255 2266 102 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1255 pair_query2266
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 65 34
        22 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1536 ordered_query4389
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 62 34
        112 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1539 ordered_query4188
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 62 65 22
        112 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2340 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 65 62 22
        22 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2343 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1256_0027 :
    rowColumnCheck integerGrams directData pair1256 27 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0027
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0027
      22 35 0 27 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1256.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0027
        1256 27 38 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 27 35
        66 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 0 35
        100 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1501 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 27 22
        100 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2345 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 0 22
        66 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1256_0281 :
    rowColumnCheck integerGrams directData pair1256 281 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0281
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0281
      22 35 4 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1256.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0281
        1256 281 38 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 23 35
        70 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1478 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 4 35
        96 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1497 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 23 22
        96 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2349 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 4 22
        70 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2368 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1256_0344 :
    rowColumnCheck integerGrams directData pair1256 344 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0344
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0344
      22 35 5 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1256.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0344
        1256 344 38 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 24 35
        78 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1479 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 5 35
        104 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1498 ordered_query0370
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 5 24 22
        104 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2350 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 5 22
        78 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2369 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1256_0406 :
    rowColumnCheck integerGrams directData pair1256 406 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0406
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0406
      22 35 6 25 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1256.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0406
        1256 406 38 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 25 35
        206 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 6 35
        232 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1499 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 25 22
        232 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2351 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 6 22
        206 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2370 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1256_0467 :
    rowColumnCheck integerGrams directData pair1256 467 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0467
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0467
      22 35 7 26 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1256.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0467
        1256 467 38 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 26 35
        198 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1481 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 26 7 35
        224 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1500 ordered_query0504
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 7 26 22
        224 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2352 ordered_query1764
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 7 22
        198 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2371 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1256_0529 :
    rowColumnCheck integerGrams directData pair1256 529 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0529
      22 35 8 29 0
      0 0 0 0
      pair_query1256.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0529
        1256 529 38 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 29 35
        6 2 19 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 8 35
        32 1 36 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 29 22
        32 1 15 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 8 22
        6 2 26 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1256_0754 :
    rowColumnCheck integerGrams directData pair1256 754 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0754
      22 35 12 28 0
      0 0 0 0
      pair_query1256.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0754
        1256 754 38 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 28 35
        2 1 16 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 12 35
        36 2 27 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 28 22
        36 2 18 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 12 22
        2 1 35 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1406 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1256_0970 :
    rowColumnCheck integerGrams directData pair1256 970 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair0970
      22 35 16 34 0
      0 0 0 0
      pair_query1256.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair0970
        1256 970 38 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 34 35
        64 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 16 35
        102 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 34 22
        102 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2361 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 16 22
        64 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1256_1160 :
    rowColumnCheck integerGrams directData pair1256 1160 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair1160
      22 35 20 30 0
      0 0 0 0
      pair_query1256.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair1160
        1256 1160 38 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 30 35
        68 1 34 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 20 35
        98 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 30 22
        98 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2365 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 20 22
        68 1 16 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1256_1212 :
    rowColumnCheck integerGrams directData pair1256 1212 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1212
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair1212
      22 35 21 36 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1256.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair1212
        1256 1212 38 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 36 35
        4 1 34 36 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1495 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 21 35
        34 1 26 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1510 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 36 22
        34 1 35 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2366 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 21 22
        4 1 26 24 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2381 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1256_1256 :
    rowColumnCheck integerGrams directData pair1256 1256 = true := by
  apply row_decoded_column integerGrams directData pair1256 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1256
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1256 pair1256
      22 35 22 35 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1256.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1256 pair1256
        1256 1256 38 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1256 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 35 35
        0 0 22 35 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 22 35
        38 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 35 22
        38 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2367 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 22 22
        0 0 35 22 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2367 (by decide +kernel))
  · exact scalar056_15

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
