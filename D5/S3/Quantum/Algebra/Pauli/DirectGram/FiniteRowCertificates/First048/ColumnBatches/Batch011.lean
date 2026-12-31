/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch011.coefficient_2100_1079
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2100_1079 :
    rowColumnCheck integerGrams directData pair2100 1079 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair1079
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair1079
      48 60 18 44 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2100.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair1079
        2100 1079 137 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 18 44 60
        147 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3234 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 44 18 60
        26 3 14 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3260 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 44 48
        26 3 10 17 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4038 ordered_query2996
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 18 48
        147 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query1254
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2100_1395 :
    rowColumnCheck integerGrams directData pair2100 1395 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair1395
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair1395
      48 60 25 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2100.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair1395
        2100 1395 137 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 45 60
        179 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 25 60
        58 3 14 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 45 48
        58 3 10 17 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4045 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 25 48
        179 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2100_1662 :
    rowColumnCheck integerGrams directData pair2100 1662 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair1662
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair1662
      48 60 32 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2100.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair1662
        2100 1662 137 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 32 46 60
        177 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3248 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 46 32 60
        56 3 14 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3262 ordered_query2204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 32 46 48
        56 3 10 17 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4052 ordered_query3130
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 32 48
        177 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query2192
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2100_2080 :
    rowColumnCheck integerGrams directData pair2100 2080 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair2080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair2080
      48 60 47 59 0
      0 0 0 0
      pair_query2100.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair2080
        2100 2080 137 2 12 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 59 60
        8 1 18 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 47 60
        129 2 23 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3275 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 59 48
        129 2 25 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 47 48
        8 1 39 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2100_2100 :
    rowColumnCheck integerGrams directData pair2100 2100 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair2100
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair2100
      48 60 48 60 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2100.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair2100
        2100 2100 137 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 60 60
        0 0 48 60 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 48 60
        137 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 60 48
        137 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 48 48
        0 0 60 48 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4068 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2100_2115 :
    rowColumnCheck integerGrams directData pair2100 2115 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair2115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair2115
      48 60 49 57 0
      0 0 0 0
      pair_query2100.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair2115
        2100 2115 137 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 57 60
        128 1 38 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 49 60
        9 2 21 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 57 48
        9 2 27 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 49 48
        128 1 19 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0788 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2100_2133 :
    rowColumnCheck integerGrams directData pair2100 2133 = true := by
  apply row_decoded_column integerGrams directData pair2100 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2100 pair2133
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2100 pair2133
      48 60 50 58 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2100.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2100 pair2133
        2100 2133 137 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2100 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 58 60
        136 1 28 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3266 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 50 60
        1 1 21 23 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3274 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 58 48
        1 1 33 31 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 50 48
        136 1 39 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2101_0107 :
    rowColumnCheck integerGrams directData pair2101 107 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0107
    107 pair_query0107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0107
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0107
      48 61 1 41 0
      0 0 0 0
      pair_query2101.permutations pair_query0107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0107
        2101 107 13 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0107
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 41 61
        17 1 11 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 1 61
        28 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 41 48
        28 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4088 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 1 48
        17 1 34 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2101_0296 :
    rowColumnCheck integerGrams directData pair2101 296 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0296
    296 pair_query0296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0296
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0296
      48 61 4 38 0
      0 0 0 0
      pair_query2101.permutations pair_query0296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0296
        2101 296 13 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0296
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 38 61
        29 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 4 61
        16 1 21 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 38 48
        16 1 14 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 4 48
        29 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4125 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2101_0357 :
    rowColumnCheck integerGrams directData pair2101 357 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0357
    357 pair_query0357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0357
      48 61 5 37 0
      0 0 0 0
      pair_query2101.permutations pair_query0357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0357
        2101 357 13 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0357
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 37 61
        21 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 5 61
        24 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 37 48
        24 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 5 48
        21 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2101_0421 :
    rowColumnCheck integerGrams directData pair2101 421 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0421
    421 pair_query0421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0421
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0421
      48 61 6 40 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2101.permutations pair_query0421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0421
        2101 421 13 3 7 3 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0421
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 40 61
        149 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3222 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 6 61
        152 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3256 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 40 48
        152 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4093 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 6 48
        149 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4127 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2101_0480 :
    rowColumnCheck integerGrams directData pair2101 480 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0480
    480 pair_query0480.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0480
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0480
      48 61 7 39 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2101.permutations pair_query0480.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0480
        2101 480 13 3 7 4 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0480
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 39 61
        157 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 7 61
        144 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 39 48
        144 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 7 48
        157 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2101_0601 :
    rowColumnCheck integerGrams directData pair2101 601 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0601
    601 pair_query0601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0601
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0601
      48 61 9 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2101.permutations pair_query0601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0601
        2101 601 13 3 7 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0601
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 43 61
        85 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3225 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 9 61
        88 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3259 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 43 48
        88 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4096 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 9 48
        85 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2101_0822 :
    rowColumnCheck integerGrams directData pair2101 822 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair0822
    822 pair_query0822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair0822
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair0822
      48 61 13 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2101.permutations pair_query0822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair0822
        2101 822 13 3 7 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query0822
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 42 61
        81 2 11 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3229 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 13 61
        92 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3258 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 42 48
        92 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4100 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 13 48
        81 2 27 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2101_2101 :
    rowColumnCheck integerGrams directData pair2101 2101 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair2101
    2101 pair_query2101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair2101
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair2101
      48 61 48 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2101.permutations pair_query2101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair2101
        2101 2101 13 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query2101
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 61 61
        0 0 48 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 48 61
        13 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 61 48
        13 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4135 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 48 48
        0 0 61 48 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4135 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2101_2149 :
    rowColumnCheck integerGrams directData pair2101 2149 = true := by
  apply row_decoded_column integerGrams directData pair2101 pair2149
    2149 pair_query2149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2101 pair2149
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2101 pair2149
      48 61 51 58 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2101.permutations pair_query2149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2101 pair2149
        2101 2149 13 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2101 pair_query2149
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 58 61
        12 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 51 61
        1 1 21 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 58 48
        1 1 34 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 51 48
        12 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2102_0108 :
    rowColumnCheck integerGrams directData pair2102 108 = true := by
  apply row_decoded_column integerGrams directData pair2102 pair0108
    108 pair_query0108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2102 pair0108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2102 pair0108
      48 62 1 42 0
      0 0 0 0
      pair_query2102.permutations pair_query0108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2102 pair0108
        2102 108 77 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2102 pair_query0108
        holo_map077 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 42 62
        17 1 11 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 1 62
        92 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3258 ordered_query0129
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 1 42 48
        92 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4155 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 1 48
        17 1 35 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2102_0363 :
    rowColumnCheck integerGrams directData pair2102 363 = true := by
  apply row_decoded_column integerGrams directData pair2102 pair0363
    363 pair_query0363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2102 pair0363
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2102 pair0363
      48 62 5 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2102.permutations pair_query0363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2102 pair0363
        2102 363 77 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2102 pair_query0363
        holo_map077 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 43 62
        21 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3221 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 5 62
        88 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3259 ordered_query0397
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 5 43 48
        88 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4159 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 5 48
        21 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2102_0538 :
    rowColumnCheck integerGrams directData pair2102 538 = true := by
  apply row_decoded_column integerGrams directData pair2102 pair0538
    538 pair_query0538.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2102 pair0538
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2102 pair0538
      48 62 8 38 0
      0 0 0 0
      pair_query2102.permutations pair_query0538.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2102 pair0538
        2102 538 77 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2102 pair_query0538
        holo_map077 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 38 62
        93 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 8 62
        16 1 21 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 38 48
        16 1 15 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 8 48
        93 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2102_0595 :
    rowColumnCheck integerGrams directData pair2102 595 = true := by
  apply row_decoded_column integerGrams directData pair2102 pair0595
    595 pair_query0595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2102 pair0595
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2102 pair0595
      48 62 9 37 0
      0 0 0 0
      pair_query2102.permutations pair_query0595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2102 pair0595
        2102 595 77 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2102 pair_query0595
        holo_map077 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 37 62
        85 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3225 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 9 62
        24 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 37 48
        24 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 9 48
        85 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
