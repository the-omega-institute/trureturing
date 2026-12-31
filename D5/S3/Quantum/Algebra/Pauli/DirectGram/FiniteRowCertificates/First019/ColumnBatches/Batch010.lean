/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch010.coefficient_1114_1065
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1114_1065 :
    rowColumnCheck integerGrams directData pair1114 1065 = true := by
  apply row_decoded_column integerGrams directData pair1114 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1114 pair1065
      19 31 18 30 0
      0 0 0 0
      pair_query1114.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1114 pair1065
        1114 1065 170 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 30 31
        8 1 34 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 18 31
        162 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 30 19
        162 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2095 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 18 19
        8 1 16 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1114_1114 :
    rowColumnCheck integerGrams directData pair1114 1114 = true := by
  apply row_decoded_column integerGrams directData pair1114 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1114
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1114 pair1114
      19 31 19 31 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1114.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1114 pair1114
        1114 1114 170 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 31 31
        0 0 19 31 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 19 31
        170 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 31 19
        170 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 19 19
        0 0 31 19 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2096 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1114_1878 :
    rowColumnCheck integerGrams directData pair1114 1878 = true := by
  apply row_decoded_column integerGrams directData pair1114 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair1878
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1114 pair1878
      19 31 39 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1114.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1114 pair1878
        1114 1878 170 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1114 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 45 31
        11 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query3046
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 39 31
        161 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query2644
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 39 45 19
        161 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2116 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 45 39 19
        11 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2122 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1114_2113 :
    rowColumnCheck integerGrams directData pair1114 2113 = true := by
  apply row_decoded_column integerGrams directData pair1114 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair2113
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1114 pair2113
      19 31 49 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1114.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1114 pair2113
        1114 2113 170 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1114 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 49 55 31
        27 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1322 ordered_query3716
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 49 31
        177 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1328 ordered_query3314
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 49 55 19
        177 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2126 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 55 49 19
        27 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2132 ordered_query3302
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1114_2248 :
    rowColumnCheck integerGrams directData pair1114 2248 = true := by
  apply row_decoded_column integerGrams directData pair1114 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1114 pair2248
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1114 pair2248
      19 31 59 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1114.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1114 pair2248
        1114 2248 170 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1114 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 59 65 31
        26 3 4 12 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1332 ordered_query4386
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 59 31
        176 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 65 19
        176 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2136 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 65 59 19
        26 3 6 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2142 ordered_query3972
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1115_0024 :
    rowColumnCheck integerGrams directData pair1115 24 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0024
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0024
      19 32 0 24 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1115.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0024
        1115 24 42 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 24 32
        130 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1273 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 0 32
        168 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1297 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 24 19
        168 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2144 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 0 19
        130 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2168 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1115_0089 :
    rowColumnCheck integerGrams directData pair1115 89 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0089
    89 pair_query0089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0089
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0089
      19 32 1 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1115.permutations pair_query0089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0089
        1115 89 42 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0089
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 23 32
        138 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1274 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 1 32
        160 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1296 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 23 19
        160 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2145 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 1 19
        138 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2167 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1115_0157 :
    rowColumnCheck integerGrams directData pair1115 157 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0157
    157 pair_query0157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0157
      19 32 2 26 0
      0 0 0 0
      pair_query1115.permutations pair_query0157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0157
        1115 157 42 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0157
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 26 32
        10 2 19 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 2 32
        32 1 33 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 26 19
        32 1 12 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2146 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 2 19
        10 2 26 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1115_0220 :
    rowColumnCheck integerGrams directData pair1115 220 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0220
    220 pair_query0220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0220
      19 32 3 25 0
      0 0 0 0
      pair_query1115.permutations pair_query0220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0220
        1115 220 42 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0220
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 25 32
        2 1 13 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 3 32
        40 2 27 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 25 19
        40 2 18 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2147 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 3 19
        2 1 32 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1115_0347 :
    rowColumnCheck integerGrams directData pair1115 347 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0347
    347 pair_query0347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0347
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0347
      19 32 5 27 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query0347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0347
        1115 347 42 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0347
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 27 32
        142 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1278 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 5 32
        164 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1300 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 27 19
        164 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2149 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 5 19
        142 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2171 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1115_0586 :
    rowColumnCheck integerGrams directData pair1115 586 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0586
    586 pair_query0586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0586
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0586
      19 32 9 28 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query0586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0586
        1115 586 42 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0586
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 28 32
        206 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1282 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 9 32
        228 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1301 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 28 19
        228 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2153 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 9 19
        206 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2172 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1115_0809 :
    rowColumnCheck integerGrams directData pair1115 809 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0809
    809 pair_query0809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0809
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0809
      19 32 13 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query0809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0809
        1115 809 42 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0809
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 29 32
        202 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 29 13 32
        224 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1302 ordered_query0903
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 13 29 19
        224 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2157 ordered_query1962
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 13 19
        202 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2173 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1115_0967 :
    rowColumnCheck integerGrams directData pair1115 967 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair0967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair0967
      19 32 16 31 0
      0 0 0 0
      pair_query1115.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair0967
        1115 967 42 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 31 32
        128 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 16 32
        170 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 31 19
        170 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 16 19
        128 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1115_1016 :
    rowColumnCheck integerGrams directData pair1115 1016 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair1016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair1016
      19 32 17 30 0
      0 0 0 0
      pair_query1115.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair1016
        1115 1016 42 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 30 32
        136 1 34 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 17 32
        162 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 30 19
        162 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 17 19
        136 1 16 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1115_1068 :
    rowColumnCheck integerGrams directData pair1115 1068 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair1068
    1068 pair_query1068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair1068
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair1068
      19 32 18 33 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1115.permutations pair_query1068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair1068
        1115 1068 42 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query1068
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 33 32
        8 1 34 36 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1291 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 18 32
        34 1 23 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 33 19
        34 1 32 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2162 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 18 19
        8 1 26 24 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2177 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1115_1115 :
    rowColumnCheck integerGrams directData pair1115 1115 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair1115
    1115 pair_query1115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair1115
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair1115
      19 32 19 32 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1115.permutations pair_query1115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair1115
        1115 1115 42 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query1115
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 32 32
        0 0 19 32 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 19 32
        42 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1305 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 32 19
        42 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 19 19
        0 0 32 19 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2163 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1115_1850 :
    rowColumnCheck integerGrams directData pair1115 1850 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair1850
    1850 pair_query1850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair1850
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair1850
      19 32 38 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query1850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair1850
        1115 1850 42 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query1850
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 45 32
        139 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1311 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 38 32
        161 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1318 ordered_query2578
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 38 45 19
        161 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2182 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 38 19
        139 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1115_2095 :
    rowColumnCheck integerGrams directData pair1115 2095 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair2095
    2095 pair_query2095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair2095
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair2095
      19 32 48 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query2095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair2095
        1115 2095 42 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query2095
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 48 55 32
        155 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1321 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 55 48 32
        177 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1328 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 55 19
        177 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3704
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 48 19
        155 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3235
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1115_2240 :
    rowColumnCheck integerGrams directData pair1115 2240 = true := by
  apply row_decoded_column integerGrams directData pair1115 pair2240
    2240 pair_query2240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1115 pair2240
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1115 pair2240
      19 32 58 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1115.permutations pair_query2240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1115 pair2240
        1115 2240 42 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1115 pair_query2240
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 58 65 32
        154 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1331 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 58 32
        176 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1338 ordered_query3918
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 58 65 19
        176 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2202 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 58 19
        154 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2209 ordered_query3905
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
