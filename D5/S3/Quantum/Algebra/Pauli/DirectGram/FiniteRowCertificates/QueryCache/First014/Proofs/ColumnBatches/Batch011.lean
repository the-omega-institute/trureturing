/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch011.coefficient_0863_0813
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0863_0813 :
    rowColumnCheck integerGrams directData pair0863 813 = true := by
  apply row_decoded_column integerGrams directData pair0863 pair0813
    813 pair_query0813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0813
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0863 pair0813
      14 30 13 33 0
      0 0 0 0
      pair_query0863.permutations pair_query0813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0863 pair0813
        863 813 232 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0813
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 33 30
        128 1 23 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0936 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 13 30
        104 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 33 14
        104 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2023 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 13 14
        128 1 6 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0273 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0863_0863 :
    rowColumnCheck integerGrams directData pair0863 863 = true := by
  apply row_decoded_column integerGrams directData pair0863 pair0863
    863 pair_query0863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0863
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0863 pair0863
      14 30 14 30 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0863.permutations pair_query0863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0863 pair0863
        863 863 232 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0863
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 30 30
        0 0 14 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 14 30
        232 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 30 14
        232 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 14 14
        0 0 30 14 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2024 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0863_0916 :
    rowColumnCheck integerGrams directData pair0863 916 = true := by
  apply row_decoded_column integerGrams directData pair0863 pair0916
    916 pair_query0916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0916
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0863 pair0916
      14 30 15 31 0
      0 0 0 0
      pair_query0863.permutations pair_query0916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0863 pair0916
        863 916 232 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0916
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 31 30
        8 1 23 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0936 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 31 15 30
        224 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0969 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 31 14
        224 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2025 ordered_query2091
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 15 14
        8 1 6 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0273 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0863_1064 :
    rowColumnCheck integerGrams directData pair0863 1064 = true := by
  apply row_decoded_column integerGrams directData pair0863 pair1064
    1064 pair_query1064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair1064
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0863 pair1064
      14 30 18 29 0
      0 0 0 0
      pair_query0863.permutations pair_query1064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0863 pair1064
        863 1064 232 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0863 pair_query1064
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 29 30
        66 2 3 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0956 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 18 30
        170 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0967 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 29 14
        170 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 18 14
        66 2 24 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0863_1246 :
    rowColumnCheck integerGrams directData pair0863 1246 = true := by
  apply row_decoded_column integerGrams directData pair0863 pair1246
    1246 pair_query1246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair1246
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0863 pair1246
      14 30 22 25 0
      0 0 0 0
      pair_query0863.permutations pair_query1246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0863 pair1246
        863 1246 232 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0863 pair_query1246
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 25 30
        138 2 4 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0960 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 22 30
        98 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 25 14
        98 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 22 14
        138 2 24 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0864_0231 :
    rowColumnCheck integerGrams directData pair0864 231 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0231
    231 pair_query0231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0231
      14 31 3 36 0
      0 0 0 0
      pair_query0864.permutations pair_query0231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0231
        864 231 224 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0231
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 36 31
        72 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 3 31
        168 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0974 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 36 14
        168 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 3 14
        72 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2113 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0864_0476 :
    rowColumnCheck integerGrams directData pair0864 476 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0476
    476 pair_query0476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0476
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0476
      14 31 7 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0864.permutations pair_query0476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0476
        864 476 224 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0476
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 35 31
        76 2 26 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 35 7 31
        172 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0973 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 35 14
        172 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2084 ordered_query2359
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 7 14
        76 2 4 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2112 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0864_0705 :
    rowColumnCheck integerGrams directData pair0864 705 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0705
    705 pair_query0705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0705
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0705
      14 31 11 34 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0864.permutations pair_query0705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0705
        864 705 224 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0705
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 34 31
        12 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 11 31
        236 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0972 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 34 14
        236 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2088 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 11 14
        12 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0864_0759 :
    rowColumnCheck integerGrams directData pair0864 759 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0759
    759 pair_query0759.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0759
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0759
      14 31 12 33 0
      0 0 0 0
      pair_query0864.permutations pair_query0759.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0759
        864 759 224 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0759
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 33 31
        136 1 13 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 12 31
        104 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 33 14
        104 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2089 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 12 14
        136 1 26 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1043 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0864_0812 :
    rowColumnCheck integerGrams directData pair0864 812 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0812
    812 pair_query0812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0812
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0812
      14 31 13 32 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0864.permutations pair_query0812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0812
        864 812 224 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0812
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 32 31
        128 1 23 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 13 31
        96 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 32 14
        96 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2090 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 13 14
        128 1 36 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0864_0864 :
    rowColumnCheck integerGrams directData pair0864 864 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0864
    864 pair_query0864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0864
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0864
      14 31 14 31 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0864.permutations pair_query0864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0864
        864 864 224 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0864
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 31 31
        0 0 14 31 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 31 14 31
        224 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0969 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 31 14
        224 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2091 ordered_query2091
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 14 14
        0 0 31 14 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2091 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0864_0915 :
    rowColumnCheck integerGrams directData pair0864 915 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair0915
    915 pair_query0915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0915
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair0915
      14 31 15 30 0
      0 0 0 0
      pair_query0864.permutations pair_query0915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair0915
        864 915 224 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0915
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 30 31
        8 1 23 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0926 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 15 31
        232 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 30 14
        232 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 15 14
        8 1 16 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0864_1112 :
    rowColumnCheck integerGrams directData pair0864 1112 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair1112
    1112 pair_query1112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair1112
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair1112
      14 31 19 29 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0864.permutations pair_query1112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair1112
        864 1112 224 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query1112
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 19 29 31
        74 3 3 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0957 ordered_query1974
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 19 31
        170 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0967 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 29 14
        170 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 29 19 14
        74 3 16 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2106 ordered_query1287
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0864_1247 :
    rowColumnCheck integerGrams directData pair0864 1247 = true := by
  apply row_decoded_column integerGrams directData pair0864 pair1247
    1247 pair_query1247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair1247
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0864 pair1247
      14 31 22 26 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0864.permutations pair_query1247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0864 pair1247
        864 1247 224 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0864 pair_query1247
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 26 31
        138 2 4 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0960 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 22 31
        106 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0964 ordered_query1505
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 22 26 14
        106 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2099 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 22 14
        138 2 26 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2103 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0865_0036 :
    rowColumnCheck integerGrams directData pair0865 36 = true := by
  apply row_decoded_column integerGrams directData pair0865 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0036
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0865 pair0036
      14 32 0 36 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0865.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0865 pair0036
        865 36 96 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 36 32
        200 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 0 32
        168 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0974 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 36 14
        168 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2144 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 0 14
        200 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0865_0293 :
    rowColumnCheck integerGrams directData pair0865 293 = true := by
  apply row_decoded_column integerGrams directData pair0865 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0865 pair0293
      14 32 4 35 0
      0 0 0 0
      pair_query0865.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0865 pair0293
        865 293 96 2 3 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 35 32
        204 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 35 4 32
        172 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0973 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 35 14
        172 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query2359
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 4 14
        204 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0865_0534 :
    rowColumnCheck integerGrams directData pair0865 534 = true := by
  apply row_decoded_column integerGrams directData pair0865 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0865 pair0534
      14 32 8 34 0
      0 0 0 0
      pair_query0865.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0865 pair0534
        865 534 96 2 3 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 34 32
        140 2 25 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 8 32
        236 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0972 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 34 14
        236 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 8 14
        140 2 4 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0865_0756 :
    rowColumnCheck integerGrams directData pair0865 756 = true := by
  apply row_decoded_column integerGrams directData pair0865 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0756
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0865 pair0756
      14 32 12 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0865.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0865 pair0756
        865 756 96 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 30 32
        136 1 13 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 12 32
        232 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0968 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 30 14
        232 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2156 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 12 14
        136 1 16 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0643 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0865_0811 :
    rowColumnCheck integerGrams directData pair0865 811 = true := by
  apply row_decoded_column integerGrams directData pair0865 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0811
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0865 pair0811
      14 32 13 31 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0865.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0865 pair0811
        865 811 96 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 31 32
        128 1 23 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0951 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0956 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 31 13 32
        224 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0969 ordered_query0903
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 13 31 14
        224 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2157 ordered_query2091
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 13 14
        128 1 26 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1073 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
