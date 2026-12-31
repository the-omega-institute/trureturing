/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch008.coefficient_2134_1353
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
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

theorem coefficient_2134_1353 :
    rowColumnCheck integerGrams directData pair2134 1353 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair1353
    1353 pair_query1353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair1353
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair1353
      50 59 24 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2134.permutations pair_query1353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair1353
        2134 1353 9 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query1353
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 45 59
        187 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 24 59
        178 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 45 50
        178 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 24 50
        187 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2134_1627 :
    rowColumnCheck integerGrams directData pair2134 1627 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair1627
    1627 pair_query1627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair1627
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair1627
      50 59 31 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2134.permutations pair_query1627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair1627
        2134 1627 9 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query1627
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 46 59
        185 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 31 59
        176 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 46 50
        176 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 31 50
        185 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3999 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2134_2079 :
    rowColumnCheck integerGrams directData pair2134 2079 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair2079
    2079 pair_query2079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair2079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair2079
      50 59 47 58 0
      0 0 0 0
      pair_query2134.permutations pair_query2079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair2079
        2134 2079 9 2 13 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query2079
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 58 59
        128 1 18 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 47 59
        137 2 23 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3408 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 58 50
        137 2 25 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 47 50
        128 1 29 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1168 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2134_2097 :
    rowColumnCheck integerGrams directData pair2134 2097 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair2097
    2097 pair_query2097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair2097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair2097
      50 59 48 57 0
      0 0 0 0
      pair_query2134.permutations pair_query2097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair2097
        2134 2097 9 2 13 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query2097
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 57 59
        136 1 38 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 48 59
        129 2 21 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 57 50
        129 2 26 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 48 50
        136 1 19 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0788 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2134_2118 :
    rowColumnCheck integerGrams directData pair2134 2118 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair2118
    2118 pair_query2118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair2118
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair2118
      50 59 49 60 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2134.permutations pair_query2118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair2118
        2134 2118 9 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query2118
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 60 59
        8 1 38 39 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 49 59
        1 1 23 22 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 60 50
        1 1 32 33 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 49 50
        8 1 29 28 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1188 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2134_2134 :
    rowColumnCheck integerGrams directData pair2134 2134 = true := by
  apply row_decoded_column integerGrams directData pair2134 pair2134
    2134 pair_query2134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2134 pair2134
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2134 pair2134
      50 59 50 59 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2134.permutations pair_query2134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2134 pair2134
        2134 2134 9 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2134 pair_query2134
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 59 59
        0 0 50 59 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 50 59
        9 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 59 50
        9 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 50 50
        0 0 59 50 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4003 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2135_0037 :
    rowColumnCheck integerGrams directData pair2135 37 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0037
      50 60 0 37 0
      0 0 0 0
      pair_query2135.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0037
        2135 37 1 1 13 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 37 60
        145 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 0 60
        144 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 37 50
        144 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 0 50
        145 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0104 :
    rowColumnCheck integerGrams directData pair2135 104 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0104
      50 60 1 38 0
      0 0 0 0
      pair_query2135.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0104
        2135 104 1 1 13 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 38 60
        153 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 1 60
        152 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 38 50
        152 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 1 50
        153 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0170 :
    rowColumnCheck integerGrams directData pair2135 170 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0170
      50 60 2 39 0
      0 0 0 0
      pair_query2135.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0170
        2135 170 1 1 13 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 39 60
        25 2 19 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 2 60
        24 2 23 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3389 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 39 50
        24 2 19 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 2 50
        25 2 27 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0235 :
    rowColumnCheck integerGrams directData pair2135 235 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0235
      50 60 3 40 0
      0 0 0 0
      pair_query2135.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0235
        2135 235 1 1 13 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 40 60
        17 1 13 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 3 60
        16 1 23 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0923 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 40 50
        16 1 13 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 3 50
        17 1 33 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1323 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0299 :
    rowColumnCheck integerGrams directData pair2135 299 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0299
      50 60 4 41 0
      0 0 0 0
      pair_query2135.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0299
        2135 299 1 1 13 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 41 60
        149 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 4 60
        148 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 41 50
        148 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 4 50
        149 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0542 :
    rowColumnCheck integerGrams directData pair2135 542 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0542
      50 60 8 42 0
      0 0 0 0
      pair_query2135.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0542
        2135 542 1 1 13 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 8 42 60
        213 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3358 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 8 60
        212 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 42 50
        212 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 8 50
        213 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query0586
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0769 :
    rowColumnCheck integerGrams directData pair2135 769 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0769
      50 60 12 43 0
      0 0 0 0
      pair_query2135.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0769
        2135 769 1 1 13 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 43 60
        209 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query2941
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 12 60
        208 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 43 50
        208 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4032 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 43 12 50
        209 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4063 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_0980 :
    rowColumnCheck integerGrams directData pair2135 980 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair0980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair0980
      50 60 16 44 0
      0 0 0 0
      pair_query2135.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair0980
        2135 980 1 1 13 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 44 60
        147 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 16 60
        146 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 44 50
        146 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 16 50
        147 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_1310 :
    rowColumnCheck integerGrams directData pair2135 1310 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair1310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair1310
      50 60 23 45 0
      0 0 0 0
      pair_query2135.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair1310
        2135 1310 1 1 13 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 45 60
        179 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 23 60
        178 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 45 50
        178 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 23 50
        179 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_1591 :
    rowColumnCheck integerGrams directData pair2135 1591 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair1591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair1591
      50 60 30 46 0
      0 0 0 0
      pair_query2135.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair1591
        2135 1591 1 1 13 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 46 60
        177 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 30 60
        176 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 46 50
        176 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 30 50
        177 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2135_2078 :
    rowColumnCheck integerGrams directData pair2135 2078 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair2078
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair2078
      50 60 47 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2135.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair2078
        2135 2078 1 1 13 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 57 60
        128 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 47 60
        129 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 57 50
        129 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4067 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 47 50
        128 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2135_2098 :
    rowColumnCheck integerGrams directData pair2135 2098 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair2098
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair2098
      50 60 48 58 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2135.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair2098
        2135 2098 1 1 13 11 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 58 60
        136 1 38 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 48 60
        137 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 58 50
        137 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4068 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 48 50
        136 1 39 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2135_2117 :
    rowColumnCheck integerGrams directData pair2135 2117 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair2117
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair2117
      50 60 49 59 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2135.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair2117
        2135 2117 1 1 13 12 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 59 60
        8 1 38 29 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 49 60
        9 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3409 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 59 50
        9 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 49 50
        8 1 39 28 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2135_2135 :
    rowColumnCheck integerGrams directData pair2135 2135 = true := by
  apply row_decoded_column integerGrams directData pair2135 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2135 pair2135
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2135 pair2135
      50 60 50 60 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2135.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2135 pair2135
        2135 2135 1 1 13 13 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2135 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 60 60
        0 0 50 60 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 50 60
        1 1 23 23 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0943 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 60 50
        1 1 33 33 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 50 50
        0 0 60 50 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4070 (by decide +kernel))
  · exact scalar065_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
