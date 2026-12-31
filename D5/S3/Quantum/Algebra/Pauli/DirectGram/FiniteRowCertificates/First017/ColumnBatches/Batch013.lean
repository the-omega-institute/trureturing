/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch013.coefficient_1018_0914
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1018_0914 :
    rowColumnCheck integerGrams directData pair1018 914 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair0914
    914 pair_query0914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0914
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair0914
      17 32 15 29 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1018.permutations pair_query0914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair0914
        1018 914 162 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0914
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 29 32
        202 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1154 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 15 32
        104 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query1037
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 15 29 17
        104 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2159 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 15 17
        202 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2173 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1018_0969 :
    rowColumnCheck integerGrams directData pair1018 969 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair0969
    969 pair_query0969.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0969
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair0969
      17 32 16 33 0
      0 0 0 0
      pair_query1018.permutations pair_query0969.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair0969
        1018 969 162 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0969
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 33 32
        8 1 14 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 16 32
        170 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1172 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 33 17
        170 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 16 17
        8 1 26 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1018_1018 :
    rowColumnCheck integerGrams directData pair1018 1018 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair1018
    1018 pair_query1018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1018
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair1018
      17 32 17 32 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1018.permutations pair_query1018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair1018
        1018 1018 162 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1018
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 32 32
        0 0 17 32 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 17 32
        162 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 32 17
        162 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 17 17
        0 0 32 17 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2161 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1018_1066 :
    rowColumnCheck integerGrams directData pair1018 1066 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair1066
    1066 pair_query1066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1066
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair1066
      17 32 18 31 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1018.permutations pair_query1066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair1066
        1018 1066 162 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1066
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 31 32
        128 1 34 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1157 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 18 32
        34 1 21 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 31 17
        34 1 32 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2162 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 18 17
        128 1 26 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2175 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1018_1113 :
    rowColumnCheck integerGrams directData pair1018 1113 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair1113
    1113 pair_query1113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair1113
      17 32 19 30 0
      0 0 0 0
      pair_query1018.permutations pair_query1113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair1113
        1018 1113 162 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1113
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 30 32
        136 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 19 32
        42 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 30 17
        42 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 19 17
        136 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1018_1905 :
    rowColumnCheck integerGrams directData pair1018 1905 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair1905
    1905 pair_query1905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1905
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair1905
      17 32 40 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1018.permutations pair_query1905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair1905
        1018 1905 162 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1905
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 40 45 32
        139 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1179 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 45 40 32
        41 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1184 ordered_query2712
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 40 45 17
        41 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2184 ordered_query3032
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 40 17
        139 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2697
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1018_2130 :
    rowColumnCheck integerGrams directData pair1018 2130 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair2130
    2130 pair_query2130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair2130
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair2130
      17 32 50 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1018.permutations pair_query2130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair2130
        1018 2130 162 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query2130
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 50 55 32
        155 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1189 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 55 50 32
        57 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1194 ordered_query3382
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 50 55 17
        57 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2194 ordered_query3702
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 50 17
        155 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3367
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1018_2255 :
    rowColumnCheck integerGrams directData pair1018 2255 = true := by
  apply row_decoded_column integerGrams directData pair1018 pair2255
    2255 pair_query2255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair2255
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1018 pair2255
      17 32 60 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1018.permutations pair_query2255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1018 pair2255
        1018 2255 162 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1018 pair_query2255
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 60 65 32
        154 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1199 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 65 60 32
        56 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1204 ordered_query4052
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 60 65 17
        56 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2204 ordered_query4372
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 60 17
        154 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query4037
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1019_0025 :
    rowColumnCheck integerGrams directData pair1019 25 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0025
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0025
      17 33 0 25 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1019.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0025
        1019 25 170 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 25 33
        10 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1139 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 0 33
        160 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1164 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 25 17
        160 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 0 17
        10 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2236 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1019_0092 :
    rowColumnCheck integerGrams directData pair1019 92 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0092
      17 33 1 26 0
      0 0 0 0
      pair_query1019.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0092
        1019 92 170 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 26 33
        2 1 11 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1140 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 1 33
        168 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 26 17
        168 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 1 17
        2 1 33 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1321 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1019_0154 :
    rowColumnCheck integerGrams directData pair1019 154 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0154
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0154
      17 33 2 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1019.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0154
        1019 154 170 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 23 33
        130 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1141 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 2 33
        40 2 25 8 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1162 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 23 17
        40 2 19 20 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2213 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 2 17
        130 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2234 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1019_0219 :
    rowColumnCheck integerGrams directData pair1019 219 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0219
      17 33 3 24 0
      0 0 0 0
      pair_query1019.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0219
        1019 219 170 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 24 33
        138 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 3 33
        32 1 31 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 24 17
        32 1 13 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 3 17
        138 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1019_0408 :
    rowColumnCheck integerGrams directData pair1019 408 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0408
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0408
      17 33 6 27 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1019.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0408
        1019 408 170 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 27 33
        134 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 6 33
        44 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1166 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 27 17
        44 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2217 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 6 17
        134 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2238 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1019_0643 :
    rowColumnCheck integerGrams directData pair1019 643 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0643
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0643
      17 33 10 28 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1019.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0643
        1019 643 170 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 28 33
        198 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1149 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 10 33
        108 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1167 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 28 17
        108 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2221 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 10 17
        198 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2239 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1019_0862 :
    rowColumnCheck integerGrams directData pair1019 862 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0862
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0862
      17 33 14 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1019.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0862
        1019 862 170 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 29 33
        194 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1153 ordered_query1976
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 14 33
        104 3 16 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1168 ordered_query0971
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 14 29 17
        104 3 10 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2225 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 29 14 17
        194 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2240 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1019_0968 :
    rowColumnCheck integerGrams directData pair1019 968 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0968
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair0968
      17 33 16 32 0
      0 0 0 0
      pair_query1019.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair0968
        1019 968 170 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 32 33
        8 1 14 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 16 33
        162 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 32 17
        162 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 16 17
        8 1 36 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1019_1019 :
    rowColumnCheck integerGrams directData pair1019 1019 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair1019
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair1019
      17 33 17 33 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1019.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair1019
        1019 1019 170 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 33 33
        0 0 17 33 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 17 33
        170 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1172 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 33 17
        170 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 17 17
        0 0 33 17 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2228 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1019_1065 :
    rowColumnCheck integerGrams directData pair1019 1065 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair1065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair1065
      17 33 18 30 0
      0 0 0 0
      pair_query1019.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair1065
        1019 1065 170 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 30 33
        128 1 34 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 18 33
        42 2 21 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 30 17
        42 2 27 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2229 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 18 17
        128 1 16 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1019_1114 :
    rowColumnCheck integerGrams directData pair1019 1114 = true := by
  apply row_decoded_column integerGrams directData pair1019 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair1114
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1019 pair1114
      17 33 19 31 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1019.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1019 pair1114
        1019 1114 170 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1019 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 31 33
        136 1 24 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1158 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 19 33
        34 1 21 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 31 17
        34 1 33 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2230 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 19 17
        136 1 36 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2242 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
  · exact scalar056_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
