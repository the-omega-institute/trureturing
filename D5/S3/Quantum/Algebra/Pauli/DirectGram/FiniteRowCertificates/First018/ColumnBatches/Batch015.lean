/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch015.coefficient_1072_1661
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1072_1661 :
    rowColumnCheck integerGrams directData pair1072 1661 = true := by
  apply row_decoded_column integerGrams directData pair1072 pair1661
    1661 pair_query1661.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1072 pair1661
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1072 pair1661
      18 37 32 45 0
      0 0 0 0
      pair_query1072.permutations pair_query1661.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1072 pair1661
        1072 1661 139 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1072 pair_query1661
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 45 37
        34 1 22 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 32 37
        169 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 45 18
        169 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 32 18
        34 1 7 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0312 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1072_2122 :
    rowColumnCheck integerGrams directData pair1072 2122 = true := by
  apply row_decoded_column integerGrams directData pair1072 pair2122
    2122 pair_query2122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1072 pair2122
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1072 pair2122
      18 37 49 64 0
      0 0 0 0
      pair_query1072.permutations pair_query2122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1072 pair2122
        1072 2122 139 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1072 pair_query2122
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 49 64 37
        19 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1255 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 49 37
        152 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1270 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 64 18
        152 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 49 18
        19 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3301
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1072_2192 :
    rowColumnCheck integerGrams directData pair1072 2192 = true := by
  apply row_decoded_column integerGrams directData pair1072 pair2192
    2192 pair_query2192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1072 pair2192
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1072 pair2192
      18 37 54 59 0
      0 0 0 0
      pair_query1072.permutations pair_query2192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1072 pair2192
        1072 2192 139 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1072 pair_query2192
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 59 37
        153 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 59 54 37
        18 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1265 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 59 18
        18 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3971
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 54 18
        153 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1073_0239 :
    rowColumnCheck integerGrams directData pair1073 239 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair0239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair0239
      18 38 3 44 0
      0 0 0 0
      pair_query1073.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair0239
        1073 239 131 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 44 38
        10 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 3 38
        137 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1250 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 44 18
        137 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 3 18
        10 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1073_0976 :
    rowColumnCheck integerGrams directData pair1073 976 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair0976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair0976
      18 38 16 40 0
      0 0 0 0
      pair_query1073.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair0976
        1073 976 131 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 40 38
        136 1 14 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 40 16 38
        11 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1246 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 40 18
        11 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query2698
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 16 18
        136 1 27 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1084 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1073_1025 :
    rowColumnCheck integerGrams directData pair1073 1025 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair1025
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair1025
      18 38 17 39 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1073.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair1025
        1073 1025 131 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 39 38
        128 1 24 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 17 38
        3 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1245 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 39 18
        3 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2563 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 17 18
        128 1 37 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1073_1073 :
    rowColumnCheck integerGrams directData pair1073 1073 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair1073
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair1073
      18 38 18 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1073.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair1073
        1073 1073 131 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 38 38
        0 0 18 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 18 38
        131 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1244 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 38 18
        131 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2564 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 18 18
        0 0 38 18 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2564 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1073_1120 :
    rowColumnCheck integerGrams directData pair1073 1120 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair1120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair1120
      18 38 19 37 0
      0 0 0 0
      pair_query1073.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair1120
        1073 1120 131 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 37 38
        8 1 24 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 19 38
        139 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1243 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 37 18
        139 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 19 18
        8 1 17 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1073_1437 :
    rowColumnCheck integerGrams directData pair1073 1437 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair1437
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair1437
      18 38 26 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1073.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair1437
        1073 1437 131 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 46 38
        40 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1232 ordered_query3120
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 26 38
        171 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1252 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 46 18
        171 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2572 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 46 26 18
        40 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2592 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1073_1695 :
    rowColumnCheck integerGrams directData pair1073 1695 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair1695
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair1695
      18 38 33 45 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1073.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair1695
        1073 1695 131 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 33 45 38
        42 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1239 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 33 38
        169 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 45 18
        169 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 33 18
        42 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query2229
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1073_2139 :
    rowColumnCheck integerGrams directData pair1073 2139 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair2139
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair2139
      18 38 50 64 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1073.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair2139
        1073 2139 131 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 50 64 38
        27 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1256 ordered_query4326
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 50 38
        152 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1270 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 64 18
        152 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 64 50 18
        27 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2610 ordered_query3368
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1073_2193 :
    rowColumnCheck integerGrams directData pair1073 2193 = true := by
  apply row_decoded_column integerGrams directData pair1073 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1073 pair2193
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1073 pair2193
      18 38 54 60 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1073.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1073 pair2193
        1073 2193 131 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1073 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 60 38
        153 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1260 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 60 54 38
        26 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1266 ordered_query3656
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 54 60 18
        26 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2600 ordered_query4038
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 54 18
        153 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1074_0044 :
    rowColumnCheck integerGrams directData pair1074 44 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair0044
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair0044
      18 39 0 44 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1074.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair0044
        1074 44 3 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 44 39
        138 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 0 39
        137 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1250 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 44 18
        137 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 0 18
        138 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2657 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1074_0973 :
    rowColumnCheck integerGrams directData pair1074 973 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair0973
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair0973
      18 39 16 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1074.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair0973
        1074 973 3 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 37 39
        136 1 14 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 16 39
        139 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1243 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 37 18
        139 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2629 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 16 18
        136 1 17 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0684 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1074_1024 :
    rowColumnCheck integerGrams directData pair1074 1024 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1024
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1024
      18 39 17 38 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1074.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1024
        1074 1024 3 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 38 39
        128 1 24 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1223 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 17 39
        131 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1244 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 38 18
        131 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2630 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 17 18
        128 1 27 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2651 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1074_1074 :
    rowColumnCheck integerGrams directData pair1074 1074 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1074
    1074 pair_query1074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1074
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1074
      18 39 18 39 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1074.permutations pair_query1074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1074
        1074 1074 3 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1074
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 39 39
        0 0 18 39 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 18 39
        3 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1245 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 39 18
        3 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 18 18
        0 0 39 18 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2631 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1074_1123 :
    rowColumnCheck integerGrams directData pair1074 1123 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1123
    1123 pair_query1123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1123
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1123
      18 39 19 40 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1074.permutations pair_query1123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1123
        1074 1123 3 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1123
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 40 39
        8 1 24 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1225 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 40 19 39
        11 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1246 ordered_query1312
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 19 40 18
        11 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2632 ordered_query2698
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 19 18
        8 1 27 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2653 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1074_1171 :
    rowColumnCheck integerGrams directData pair1074 1171 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1171
    1171 pair_query1171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1171
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1171
      18 39 20 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1074.permutations pair_query1171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1171
        1074 1171 3 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1171
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 41 39
        140 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1226 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 41 20 39
        143 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1247 ordered_query1379
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 20 41 18
        143 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2633 ordered_query2765
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 20 18
        140 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2654 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1074_1218 :
    rowColumnCheck integerGrams directData pair1074 1218 = true := by
  apply row_decoded_column integerGrams directData pair1074 pair1218
    1218 pair_query1218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1074 pair1218
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1074 pair1218
      18 39 21 42 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1074.permutations pair_query1218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1074 pair1218
        1074 1218 3 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1074 pair_query1218
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 42 39
        204 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1227 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 42 21 39
        207 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1248 ordered_query1446
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 21 42 18
        207 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2634 ordered_query2832
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 21 18
        204 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2655 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
