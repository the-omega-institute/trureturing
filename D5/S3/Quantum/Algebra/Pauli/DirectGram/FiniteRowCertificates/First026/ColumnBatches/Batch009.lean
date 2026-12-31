/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch009.coefficient_1428_1388
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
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

theorem coefficient_1428_1388 :
    rowColumnCheck integerGrams directData pair1428 1388 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1388
    1388 pair_query1388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1388
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1388
      26 37 25 38 0
      0 0 0 0
      pair_query1428.permutations pair_query1388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1388
        1428 1388 163 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1388
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 38 37
        8 1 35 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 38 25 37
        171 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1780 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 38 26
        171 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query2572
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 25 26
        8 1 7 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0305 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1428_1428 :
    rowColumnCheck integerGrams directData pair1428 1428 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1428
    1428 pair_query1428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1428
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1428
      26 37 26 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1428.permutations pair_query1428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1428
        1428 1428 163 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1428
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 37 37
        0 0 26 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 37 26 37
        163 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1779 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 37 26
        163 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query2505
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 26 26
        0 0 37 26 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2505 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1428_1694 :
    rowColumnCheck integerGrams directData pair1428 1694 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1694
    1694 pair_query1694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1694
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1694
      26 37 33 44 0
      0 0 0 0
      pair_query1428.permutations pair_query1694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1694
        1428 1694 163 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1694
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 44 37
        2 1 23 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 44 33 37
        161 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1786 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 44 26
        161 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query2974
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 33 26
        2 1 7 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1428_2140 :
    rowColumnCheck integerGrams directData pair1428 2140 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair2140
    2140 pair_query2140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair2140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair2140
      26 37 50 65 0
      0 0 0 0
      pair_query1428.permutations pair_query2140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair2140
        1428 2140 163 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query2140
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 65 37
        51 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 50 37
        144 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 65 26
        144 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 50 26
        51 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1428_2205 :
    rowColumnCheck integerGrams directData pair1428 2205 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair2205
    2205 pair_query2205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair2205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair2205
      26 37 55 60 0
      0 0 0 0
      pair_query1428.permutations pair_query2205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair2205
        1428 2205 163 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query2205
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 60 37
        145 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 55 37
        50 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 60 26
        50 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 55 26
        145 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1429_0176 :
    rowColumnCheck integerGrams directData pair1429 176 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair0176
    176 pair_query0176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair0176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair0176
      26 38 2 45 0
      0 0 0 0
      pair_query1429.permutations pair_query0176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair0176
        1429 176 171 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query0176
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 45 38
        42 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 2 38
        129 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 45 26
        129 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 2 26
        42 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1429_1081 :
    rowColumnCheck integerGrams directData pair1429 1081 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1081
    1081 pair_query1081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1081
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1081
      26 38 18 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1429.permutations pair_query1081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1081
        1429 1081 171 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1081
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 46 38
        40 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query3120
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 46 18 38
        131 3 5 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1788 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 46 26
        131 3 10 13 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2564 ordered_query3108
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 46 18 26
        40 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2592 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1429_1304 :
    rowColumnCheck integerGrams directData pair1429 1304 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1304
    1304 pair_query1304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1304
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1304
      26 38 23 39 0
      0 0 0 0
      pair_query1429.permutations pair_query1304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1304
        1429 1304 171 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1304
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 39 38
        128 1 15 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 39 23 38
        43 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1781 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 39 26
        43 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query2639
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 23 26
        128 1 37 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1485 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1429_1348 :
    rowColumnCheck integerGrams directData pair1429 1348 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1348
    1348 pair_query1348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1348
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1348
      26 38 24 40 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1429.permutations pair_query1348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1348
        1429 1348 171 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1348
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 40 38
        136 1 35 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 24 38
        35 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1782 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 40 26
        35 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 24 26
        136 1 27 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1105 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1429_1387 :
    rowColumnCheck integerGrams directData pair1429 1387 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1387
    1387 pair_query1387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1387
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1387
      26 38 25 37 0
      0 0 0 0
      pair_query1429.permutations pair_query1387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1387
        1429 1387 171 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1387
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 37 38
        8 1 35 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 37 25 38
        163 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1779 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 37 26
        163 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2571 ordered_query2505
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 25 26
        8 1 17 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1429_1429 :
    rowColumnCheck integerGrams directData pair1429 1429 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1429
    1429 pair_query1429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1429
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1429
      26 38 26 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1429.permutations pair_query1429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1429
        1429 1429 171 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1429
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 38 38
        0 0 26 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 38 26 38
        171 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1780 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 38 26
        171 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query2572
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 26 26
        0 0 38 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2572 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1429_1660 :
    rowColumnCheck integerGrams directData pair1429 1660 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair1660
    1660 pair_query1660.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair1660
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair1660
      26 38 32 44 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1429.permutations pair_query1660.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair1660
        1429 1660 171 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query1660
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 44 38
        10 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 44 32 38
        161 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1786 ordered_query2182
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 32 44 26
        161 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2578 ordered_query2974
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 32 26
        10 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1429_2123 :
    rowColumnCheck integerGrams directData pair1429 2123 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair2123
    2123 pair_query2123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair2123
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair2123
      26 38 49 65 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1429.permutations pair_query2123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair2123
        1429 2123 171 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query2123
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 65 38
        59 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1791 ordered_query4393
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 49 38
        144 2 6 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1807 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 65 26
        144 2 27 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 65 49 26
        59 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2611 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1429_2204 :
    rowColumnCheck integerGrams directData pair1429 2204 = true := by
  apply row_decoded_column integerGrams directData pair1429 pair2204
    2204 pair_query2204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1429 pair2204
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1429 pair2204
      26 38 55 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1429.permutations pair_query2204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1429 pair2204
        1429 2204 171 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1429 pair_query2204
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 59 38
        145 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query3991
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 59 55 38
        58 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1801 ordered_query3723
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 55 59 26
        58 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2601 ordered_query3979
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 59 55 26
        145 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2605 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1430_0111 :
    rowColumnCheck integerGrams directData pair1430 111 = true := by
  apply row_decoded_column integerGrams directData pair1430 pair0111
    111 pair_query0111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1430 pair0111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1430 pair0111
      26 39 1 45 0
      0 0 0 0
      pair_query1430.permutations pair_query0111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1430 pair0111
        1430 111 43 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1430 pair_query0111
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 45 39
        170 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 1 39
        129 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 45 26
        129 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 1 26
        170 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2658 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1430_1032 :
    rowColumnCheck integerGrams directData pair1430 1032 = true := by
  apply row_decoded_column integerGrams directData pair1430 pair1032
    1032 pair_query1032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1430 pair1032
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1430 pair1032
      26 39 17 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1430.permutations pair_query1032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1430 pair1032
        1430 1032 43 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1430 pair_query1032
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 46 39
        168 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 46 17 39
        131 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1788 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 46 26
        131 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2630 ordered_query3108
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 17 26
        168 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1430_1303 :
    rowColumnCheck integerGrams directData pair1430 1303 = true := by
  apply row_decoded_column integerGrams directData pair1430 pair1303
    1303 pair_query1303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1430 pair1303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1430 pair1303
      26 39 23 38 0
      0 0 0 0
      pair_query1430.permutations pair_query1303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1430 pair1303
        1430 1303 43 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1430 pair_query1303
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 38 39
        128 1 15 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 38 23 39
        171 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1780 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 38 26
        171 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query2572
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 23 26
        128 1 27 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1085 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1430_1345 :
    rowColumnCheck integerGrams directData pair1430 1345 = true := by
  apply row_decoded_column integerGrams directData pair1430 pair1345
    1345 pair_query1345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1430 pair1345
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1430 pair1345
      26 39 24 37 0
      0 0 0 0
      pair_query1430.permutations pair_query1345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1430 pair1345
        1430 1345 43 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1430 pair_query1345
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 37 39
        136 1 35 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 37 24 39
        163 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1779 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 37 26
        163 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2637 ordered_query2505
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 24 26
        136 1 17 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1430_1390 :
    rowColumnCheck integerGrams directData pair1430 1390 = true := by
  apply row_decoded_column integerGrams directData pair1430 pair1390
    1390 pair_query1390.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1430 pair1390
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1430 pair1390
      26 39 25 40 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1430.permutations pair_query1390.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1430 pair1390
        1430 1390 43 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1430 pair_query1390
        holo_map043 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 40 39
        8 1 35 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 25 39
        35 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1782 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 40 26
        35 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2638 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 25 26
        8 1 27 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1105 (by decide +kernel))
  · exact scalar036_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
