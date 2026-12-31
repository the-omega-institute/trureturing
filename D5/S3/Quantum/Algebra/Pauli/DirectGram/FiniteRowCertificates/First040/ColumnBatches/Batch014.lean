/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch014
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch014.coefficient_1919_0833
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1919_0833 :
    rowColumnCheck integerGrams directData pair1919 833 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0833
    833 pair_query0833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0833
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0833
      40 59 13 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query0833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0833
        1919 833 25 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0833
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 53 59
        201 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2693 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 13 59
        208 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2733 ordered_query0930
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 13 53 40
        208 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3966 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 13 40
        201 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4006 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1919_1040 :
    rowColumnCheck integerGrams directData pair1919 1040 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1040
    1040 pair_query1040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1040
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1040
      40 59 17 54 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query1040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1040
        1919 1040 25 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1040
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 54 59
        139 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2697 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 17 59
        146 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2734 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 54 40
        146 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3970 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 17 40
        139 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4007 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1919_1363 :
    rowColumnCheck integerGrams directData pair1919 1363 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1363
    1363 pair_query1363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1363
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1363
      40 59 24 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query1363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1363
        1919 1363 25 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1363
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 55 59
        171 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2704 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 24 59
        178 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2735 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 55 40
        178 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3977 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 24 40
        171 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4008 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1919_1637 :
    rowColumnCheck integerGrams directData pair1919 1637 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1637
    1637 pair_query1637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1637
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1637
      40 59 31 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query1637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1637
        1919 1637 25 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1637
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 56 59
        169 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2711 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 31 59
        176 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2736 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 56 40
        176 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3984 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 31 40
        169 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4009 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1919_1834 :
    rowColumnCheck integerGrams directData pair1919 1834 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1834
    1834 pair_query1834.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1834
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1834
      40 59 37 58 0
      0 0 0 0
      pair_query1919.permutations pair_query1834.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1834
        1919 1834 25 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1834
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 58 59
        128 1 17 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 37 59
        153 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 58 40
        153 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 37 40
        128 1 29 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1167 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1919_1862 :
    rowColumnCheck integerGrams directData pair1919 1862 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1862
    1862 pair_query1862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1862
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1862
      40 59 38 57 0
      0 0 0 0
      pair_query1919.permutations pair_query1862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1862
        1919 1862 25 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1862
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 57 59
        136 1 37 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 38 59
        145 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 57 40
        145 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 38 40
        136 1 19 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0787 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1919_1893 :
    rowColumnCheck integerGrams directData pair1919 1893 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1893
    1893 pair_query1893.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1893
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1893
      40 59 39 60 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1919.permutations pair_query1893.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1893
        1919 1893 25 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1893
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 60 59
        8 1 37 39 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 39 59
        17 1 23 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 60 40
        17 1 32 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3992 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 39 40
        8 1 29 27 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1187 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1919_1919 :
    rowColumnCheck integerGrams directData pair1919 1919 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair1919
    1919 pair_query1919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair1919
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair1919
      40 59 40 59 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1919.permutations pair_query1919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair1919
        1919 1919 25 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query1919
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 59 59
        0 0 40 59 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 40 59
        25 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2739 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 59 40
        25 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 40 40
        0 0 59 40 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3993 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1920_0047 :
    rowColumnCheck integerGrams directData pair1920 47 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0047
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0047
      40 60 0 47 0
      0 0 0 0
      pair_query1920.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0047
        1920 47 17 1 13 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 47 60
        129 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 0 60
        144 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 47 40
        144 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 0 40
        129 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0114 :
    rowColumnCheck integerGrams directData pair1920 114 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0114
      40 60 1 48 0
      0 0 0 0
      pair_query1920.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0114
        1920 114 17 1 13 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 48 60
        137 2 19 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 1 60
        152 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2728 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 48 40
        152 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 1 40
        137 2 27 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0180 :
    rowColumnCheck integerGrams directData pair1920 180 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0180
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0180
      40 60 2 49 0
      0 0 0 0
      pair_query1920.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0180
        1920 180 17 1 13 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 49 60
        9 2 19 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 2 60
        24 2 27 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 49 40
        24 2 19 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 2 40
        9 2 27 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0245 :
    rowColumnCheck integerGrams directData pair1920 245 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0245
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0245
      40 60 3 50 0
      0 0 0 0
      pair_query1920.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0245
        1920 245 17 1 13 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 50 60
        1 1 13 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 3 60
        16 1 33 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 50 40
        16 1 13 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 3 40
        1 1 33 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1323 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0309 :
    rowColumnCheck integerGrams directData pair1920 309 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0309
      40 60 4 51 0
      0 0 0 0
      pair_query1920.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0309
        1920 309 17 1 13 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 51 60
        133 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2684 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 4 60
        148 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 51 40
        148 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 4 40
        133 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0552 :
    rowColumnCheck integerGrams directData pair1920 552 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0552
      40 60 8 52 0
      0 0 0 0
      pair_query1920.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0552
        1920 552 17 1 13 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 52 60
        197 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2688 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 8 60
        212 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 52 40
        212 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 8 40
        197 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0779 :
    rowColumnCheck integerGrams directData pair1920 779 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0779
      40 60 12 53 0
      0 0 0 0
      pair_query1920.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0779
        1920 779 17 1 13 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 53 60
        193 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2692 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 12 60
        208 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 53 40
        208 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4032 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 12 40
        193 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_0990 :
    rowColumnCheck integerGrams directData pair1920 990 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair0990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair0990
      40 60 16 54 0
      0 0 0 0
      pair_query1920.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair0990
        1920 990 17 1 13 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 54 60
        131 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2696 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 16 60
        146 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 54 40
        146 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 16 40
        131 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_1320 :
    rowColumnCheck integerGrams directData pair1920 1320 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair1320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair1320
      40 60 23 55 0
      0 0 0 0
      pair_query1920.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair1320
        1920 1320 17 1 13 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 23 55 60
        163 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2703 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 23 60
        178 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2735 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 55 40
        178 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 23 40
        163 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query1581
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_1601 :
    rowColumnCheck integerGrams directData pair1920 1601 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair1601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair1601
      40 60 30 56 0
      0 0 0 0
      pair_query1920.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair1601
        1920 1601 17 1 13 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 30 56 60
        161 3 8 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2710 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 30 60
        176 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 56 40
        176 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 30 40
        161 3 16 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query2050
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1920_1833 :
    rowColumnCheck integerGrams directData pair1920 1833 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair1833
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair1833
      40 60 37 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1920.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair1833
        1920 1833 17 1 13 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 57 60
        128 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2717 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 37 60
        145 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2737 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 57 40
        145 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4057 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 37 40
        128 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1920_1863 :
    rowColumnCheck integerGrams directData pair1920 1863 = true := by
  apply row_decoded_column integerGrams directData pair1920 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1920 pair1863
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1920 pair1863
      40 60 38 58 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1920.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1920 pair1863
        1920 1863 17 1 13 11 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1920 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 58 60
        136 1 37 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 38 60
        153 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2738 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 58 40
        153 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 38 40
        136 1 39 27 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1587 (by decide +kernel))
  · exact scalar065_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
