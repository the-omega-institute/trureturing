/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch010.coefficient_1387_1081
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1387_1081 :
    rowColumnCheck integerGrams directData pair1387 1081 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1081
    1081 pair_query1081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1081
      25 37 18 46 0
      0 0 0 0
      pair_query1387.permutations pair_query1081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1081
        1387 1081 171 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1081
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 46 37
        32 1 22 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 46 18 37
        139 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1721 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 46 25
        139 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query3107
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 18 25
        32 1 7 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0312 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1387_1304 :
    rowColumnCheck integerGrams directData pair1387 1304 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1304
    1304 pair_query1304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1304
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1304
      25 37 23 39 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1387.permutations pair_query1304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1304
        1387 1304 171 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1304
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 39 37
        136 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 23 37
        35 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1714 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 39 25
        35 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 23 25
        136 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1387_1348 :
    rowColumnCheck integerGrams directData pair1387 1348 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1348
    1348 pair_query1348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1348
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1348
      25 37 24 40 0
      0 0 0 0
      pair_query1387.permutations pair_query1348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1348
        1387 1348 171 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1348
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 40 37
        128 1 25 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 40 24 37
        43 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1715 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 40 25
        43 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query2705
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 24 25
        128 1 7 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0315 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1387_1387 :
    rowColumnCheck integerGrams directData pair1387 1387 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1387
    1387 pair_query1387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1387
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1387
      25 37 25 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1387.permutations pair_query1387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1387
        1387 1387 171 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1387
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 37 37
        0 0 25 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 37 25 37
        171 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1712 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 37 25
        171 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query2504
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 25 25
        0 0 37 25 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2504 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1387_1429 :
    rowColumnCheck integerGrams directData pair1387 1429 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1429
    1429 pair_query1429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1429
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1429
      25 37 26 38 0
      0 0 0 0
      pair_query1387.permutations pair_query1429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1429
        1387 1429 171 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1429
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 38 37
        8 1 25 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 38 26 37
        163 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1713 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 38 25
        163 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query2571
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 26 25
        8 1 7 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0315 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1387_1660 :
    rowColumnCheck integerGrams directData pair1387 1660 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair1660
    1660 pair_query1660.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair1660
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair1660
      25 37 32 44 0
      0 0 0 0
      pair_query1387.permutations pair_query1660.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair1660
        1387 1660 171 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query1660
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 44 37
        2 1 22 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 32 37
        169 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1719 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 44 25
        169 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 32 25
        2 1 7 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0312 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1387_2123 :
    rowColumnCheck integerGrams directData pair1387 2123 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair2123
    2123 pair_query2123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair2123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair2123
      25 37 49 65 0
      0 0 0 0
      pair_query1387.permutations pair_query2123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair2123
        1387 2123 171 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query2123
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 49 65 37
        51 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1724 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 49 37
        152 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1740 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 65 25
        152 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 49 25
        51 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3308
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1387_2204 :
    rowColumnCheck integerGrams directData pair1387 2204 = true := by
  apply row_decoded_column integerGrams directData pair1387 pair2204
    2204 pair_query2204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1387 pair2204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1387 pair2204
      25 37 55 59 0
      0 0 0 0
      pair_query1387.permutations pair_query2204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1387 pair2204
        1387 2204 171 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1387 pair_query2204
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 59 37
        153 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1730 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 59 55 37
        50 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1734 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 59 25
        50 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3978
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 55 25
        153 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1388_0240 :
    rowColumnCheck integerGrams directData pair1388 240 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair0240
    240 pair_query0240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair0240
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair0240
      25 38 3 45 0
      0 0 0 0
      pair_query1388.permutations pair_query0240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair0240
        1388 240 163 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query0240
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 45 38
        42 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1678 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 3 38
        137 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1720 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 45 25
        137 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 3 25
        42 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1388_1129 :
    rowColumnCheck integerGrams directData pair1388 1129 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1129
    1129 pair_query1129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1129
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1129
      25 38 19 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1388.permutations pair_query1129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1129
        1388 1129 163 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1129
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 46 38
        40 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query3120
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 46 19 38
        139 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1721 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 46 25
        139 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query3107
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 46 19 25
        40 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2592 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1388_1305 :
    rowColumnCheck integerGrams directData pair1388 1305 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1305
    1305 pair_query1305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1305
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1305
      25 38 23 40 0
      0 0 0 0
      pair_query1388.permutations pair_query1305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1305
        1388 1305 163 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1305
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 40 38
        136 1 15 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 40 23 38
        43 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1715 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 40 25
        43 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query2705
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 23 25
        136 1 27 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1085 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1388_1347 :
    rowColumnCheck integerGrams directData pair1388 1347 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1347
    1347 pair_query1347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1347
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1347
      25 38 24 39 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1388.permutations pair_query1347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1347
        1388 1347 163 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1347
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 39 38
        128 1 25 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 24 38
        35 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1714 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 39 25
        35 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 24 25
        128 1 37 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1515 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1388_1388 :
    rowColumnCheck integerGrams directData pair1388 1388 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1388
    1388 pair_query1388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1388
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1388
      25 38 25 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1388.permutations pair_query1388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1388
        1388 1388 163 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1388
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 38 38
        0 0 25 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 38 25 38
        163 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1713 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 38 25
        163 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2571 ordered_query2571
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 25 25
        0 0 38 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2571 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1388_1428 :
    rowColumnCheck integerGrams directData pair1388 1428 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1428
    1428 pair_query1428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1428
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1428
      25 38 26 37 0
      0 0 0 0
      pair_query1388.permutations pair_query1428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1428
        1388 1428 163 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1428
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 37 38
        8 1 25 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 37 26 38
        171 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1712 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 37 25
        171 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query2504
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 26 25
        8 1 17 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0715 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1388_1694 :
    rowColumnCheck integerGrams directData pair1388 1694 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair1694
    1694 pair_query1694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair1694
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair1694
      25 38 33 44 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1388.permutations pair_query1694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair1694
        1388 1694 163 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query1694
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 44 38
        10 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1708 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 33 38
        169 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1719 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 44 25
        169 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2579 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 33 25
        10 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2590 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1388_2140 :
    rowColumnCheck integerGrams directData pair1388 2140 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair2140
    2140 pair_query2140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair2140
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair2140
      25 38 50 65 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1388.permutations pair_query2140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair2140
        1388 2140 163 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query2140
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 50 65 38
        59 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1725 ordered_query4393
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 50 38
        152 2 6 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1740 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 65 25
        152 2 26 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 65 50 25
        59 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2611 ordered_query3375
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1388_2205 :
    rowColumnCheck integerGrams directData pair1388 2205 = true := by
  apply row_decoded_column integerGrams directData pair1388 pair2205
    2205 pair_query2205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1388 pair2205
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1388 pair2205
      25 38 55 60 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1388.permutations pair_query2205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1388 pair2205
        1388 2205 163 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1388 pair_query2205
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 60 38
        153 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1730 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 60 55 38
        58 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1735 ordered_query3723
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 55 60 25
        58 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2601 ordered_query4045
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 55 25
        153 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1389_0045 :
    rowColumnCheck integerGrams directData pair1389 45 = true := by
  apply row_decoded_column integerGrams directData pair1389 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1389 pair0045
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1389 pair0045
      25 39 0 45 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1389.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1389 pair0045
        1389 45 35 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1389 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 45 39
        170 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 0 39
        137 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1720 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 45 25
        137 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 0 25
        170 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2658 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1389_0982 :
    rowColumnCheck integerGrams directData pair1389 982 = true := by
  apply row_decoded_column integerGrams directData pair1389 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1389 pair0982
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1389 pair0982
      25 39 16 46 0
      0 0 0 0
      pair_query1389.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1389 pair0982
        1389 982 35 2 3 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1389 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 46 39
        168 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 46 16 39
        139 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1721 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 46 25
        139 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2629 ordered_query3107
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 16 25
        168 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
