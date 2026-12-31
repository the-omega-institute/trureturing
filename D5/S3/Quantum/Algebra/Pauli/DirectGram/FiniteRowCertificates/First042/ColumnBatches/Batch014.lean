/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch014
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch014.coefficient_1972_1972
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1972_1972 :
    rowColumnCheck integerGrams directData pair1972 1972 = true := by
  apply row_decoded_column integerGrams directData pair1972 pair1972
    1972 pair_query1972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1972 pair1972
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1972 pair1972
      42 61 42 61 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1972.permutations pair_query1972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1972 pair1972
        1972 1972 81 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1972 pair_query1972
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 61 61
        0 0 42 61 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 42 61
        81 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2875 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 61 42
        81 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 42 42
        0 0 61 42 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4129 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1972_1992 :
    rowColumnCheck integerGrams directData pair1972 1992 = true := by
  apply row_decoded_column integerGrams directData pair1972 pair1992
    1992 pair_query1992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1972 pair1992
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1972 pair1992
      42 61 43 57 0
      0 0 0 0
      pair_query1972.permutations pair_query1992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1972 pair1992
        1972 1992 81 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1972 pair_query1992
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 57 61
        4 1 27 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 43 61
        85 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 57 42
        85 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 43 42
        4 1 19 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0797 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0047 :
    rowColumnCheck integerGrams directData pair1973 47 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0047
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0047
      42 62 0 47 0
      0 0 0 0
      pair_query1973.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0047
        1973 47 17 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 47 62
        69 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2814 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 0 62
        84 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 47 42
        84 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4154 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 0 42
        69 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0114 :
    rowColumnCheck integerGrams directData pair1973 114 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0114
      42 62 1 48 0
      0 0 0 0
      pair_query1973.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0114
        1973 114 17 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 48 62
        77 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 48 1 62
        92 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2862 ordered_query0129
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 1 48 42
        92 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4155 ordered_query3258
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 1 42
        77 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0180 :
    rowColumnCheck integerGrams directData pair1973 180 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0180
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0180
      42 62 2 49 0
      0 0 0 0
      pair_query1973.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0180
        1973 180 17 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 49 62
        205 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 2 62
        220 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2863 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 49 42
        220 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 2 42
        205 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0245 :
    rowColumnCheck integerGrams directData pair1973 245 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0245
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0245
      42 62 3 50 0
      0 0 0 0
      pair_query1973.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0245
        1973 245 17 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 50 62
        197 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 50 3 62
        212 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2864 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 50 42
        212 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4157 ordered_query3392
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 3 42
        197 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0309 :
    rowColumnCheck integerGrams directData pair1973 309 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0309
      42 62 4 51 0
      0 0 0 0
      pair_query1973.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0309
        1973 309 17 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 51 62
        65 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 4 62
        80 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 51 42
        80 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 4 42
        65 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0552 :
    rowColumnCheck integerGrams directData pair1973 552 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0552
      42 62 8 52 0
      0 0 0 0
      pair_query1973.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0552
        1973 552 17 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 52 62
        1 1 15 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 8 62
        16 1 35 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 52 42
        16 1 15 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 8 42
        1 1 35 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0779 :
    rowColumnCheck integerGrams directData pair1973 779 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0779
      42 62 12 53 0
      0 0 0 0
      pair_query1973.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0779
        1973 779 17 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 53 62
        5 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 12 62
        20 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2867 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 53 42
        20 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 12 42
        5 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_0990 :
    rowColumnCheck integerGrams directData pair1973 990 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair0990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair0990
      42 62 16 54 0
      0 0 0 0
      pair_query1973.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair0990
        1973 990 17 1 15 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 54 62
        71 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2830 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 54 16 62
        86 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2868 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 54 42
        86 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query3660
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 16 42
        71 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_1320 :
    rowColumnCheck integerGrams directData pair1973 1320 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1320
      42 62 23 55 0
      0 0 0 0
      pair_query1973.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1320
        1973 1320 17 1 15 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 55 62
        103 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2837 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 23 62
        118 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2869 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 55 42
        118 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 23 42
        103 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_1601 :
    rowColumnCheck integerGrams directData pair1973 1601 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1601
      42 62 30 56 0
      0 0 0 0
      pair_query1973.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1601
        1973 1601 17 1 15 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 56 62
        101 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2844 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 30 62
        116 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 56 42
        116 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 30 42
        101 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1973_1833 :
    rowColumnCheck integerGrams directData pair1973 1833 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1833
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1833
      42 62 37 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1973.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1833
        1973 1833 17 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 57 62
        68 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2851 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 37 62
        85 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2871 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 57 42
        85 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4191 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 37 42
        68 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1973_1863 :
    rowColumnCheck integerGrams directData pair1973 1863 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1863
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1863
      42 62 38 58 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1973.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1863
        1973 1863 17 1 15 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 58 62
        76 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2852 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 58 38 62
        93 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2872 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 58 42
        93 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4192 ordered_query3928
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 38 42
        76 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4212 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1973_1892 :
    rowColumnCheck integerGrams directData pair1973 1892 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1892
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1892
      42 62 39 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1973.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1892
        1973 1892 17 1 15 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 59 62
        204 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2853 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 39 62
        221 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2873 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 59 42
        221 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4193 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 39 42
        204 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4213 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1973_1920 :
    rowColumnCheck integerGrams directData pair1973 1920 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1920
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1920
      42 62 40 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1973.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1920
        1973 1920 17 1 15 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 60 62
        196 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2854 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 60 40 62
        213 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2874 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 60 42
        213 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4194 ordered_query4062
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 40 42
        196 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4214 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1973_1947 :
    rowColumnCheck integerGrams directData pair1973 1947 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1947
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1947
      42 62 41 61 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1973.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1947
        1973 1947 17 1 15 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 61 62
        64 1 27 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 41 62
        81 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2875 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 61 42
        81 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4195 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 41 42
        64 1 29 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1973_1973 :
    rowColumnCheck integerGrams directData pair1973 1973 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1973
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1973
      42 62 42 62 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1973.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1973
        1973 1973 17 1 15 15 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 62 62
        0 0 42 62 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 42 62
        17 1 25 25 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 62 42
        17 1 35 35 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 42 42
        0 0 62 42 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4196 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1973_1998 :
    rowColumnCheck integerGrams directData pair1973 1998 = true := by
  apply row_decoded_column integerGrams directData pair1973 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1973 pair1998
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1973 pair1998
      42 62 43 63 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1973.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1973 pair1998
        1973 1998 17 1 15 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1973 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 63 62
        4 1 27 39 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 43 62
        21 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2877 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 63 42
        21 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 43 42
        4 1 29 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
