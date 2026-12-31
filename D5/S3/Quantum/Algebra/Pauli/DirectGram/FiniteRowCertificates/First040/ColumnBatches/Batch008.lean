/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch008.coefficient_1909_0843
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1909_0843 :
    rowColumnCheck integerGrams directData pair1909 843 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair0843
    843 pair_query0843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair0843
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair0843
      40 49 13 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1909.permutations pair_query0843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair0843
        1909 843 24 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query0843
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 63 49
        201 3 10 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2693 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 63 13 49
        209 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2743 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 63 40
        209 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query4261
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 13 40
        201 3 14 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1909_1050 :
    rowColumnCheck integerGrams directData pair1909 1050 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1050
    1050 pair_query1050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1050
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1050
      40 49 17 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1909.permutations pair_query1050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1050
        1909 1050 24 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1050
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 64 49
        139 3 10 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2697 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 64 17 49
        147 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2744 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 64 40
        147 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query4328
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 17 40
        139 3 14 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1909_1373 :
    rowColumnCheck integerGrams directData pair1909 1373 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1373
    1373 pair_query1373.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1373
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1373
      40 49 24 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1909.permutations pair_query1373.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1373
        1909 1373 24 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1373
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 65 49
        171 3 10 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2704 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 65 24 49
        179 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2745 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 65 40
        179 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query4395
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 24 40
        171 3 14 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1909_1647 :
    rowColumnCheck integerGrams directData pair1909 1647 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1647
    1647 pair_query1647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1647
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1647
      40 49 31 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1909.permutations pair_query1647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1647
        1909 1647 24 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1647
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 66 49
        169 3 10 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2711 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 66 31 49
        177 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2746 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 66 40
        177 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query4462
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 31 40
        169 3 14 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1909_1824 :
    rowColumnCheck integerGrams directData pair1909 1824 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1824
    1824 pair_query1824.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1824
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1824
      40 49 37 48 0
      0 0 0 0
      pair_query1909.permutations pair_query1824.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1824
        1909 1824 24 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1824
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 48 49
        128 1 17 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 37 49
        152 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2728 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 48 40
        152 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 37 40
        128 1 28 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1127 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1909_1852 :
    rowColumnCheck integerGrams directData pair1909 1852 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1852
    1852 pair_query1852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1852
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1852
      40 49 38 47 0
      0 0 0 0
      pair_query1909.permutations pair_query1852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1852
        1909 1852 24 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1852
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 47 49
        136 1 37 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 38 49
        144 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 47 40
        144 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 38 40
        136 1 18 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1909_1883 :
    rowColumnCheck integerGrams directData pair1909 1883 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1883
    1883 pair_query1883.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1883
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1883
      40 49 39 50 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1909.permutations pair_query1883.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1883
        1909 1883 24 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1883
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 50 49
        8 1 37 38 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 39 49
        16 1 33 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2730 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 50 40
        16 1 22 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 39 40
        8 1 28 27 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1147 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1909_1909 :
    rowColumnCheck integerGrams directData pair1909 1909 = true := by
  apply row_decoded_column integerGrams directData pair1909 pair1909
    1909 pair_query1909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1909 pair1909
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1909 pair1909
      40 49 40 49 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1909.permutations pair_query1909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1909 pair1909
        1909 1909 24 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1909 pair_query1909
        holo_map024 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 49 49
        0 0 40 49 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 40 49
        24 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 49 40
        24 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 40 40
        0 0 49 40 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3323 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1910_0057 :
    rowColumnCheck integerGrams directData pair1910 57 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0057
      40 50 0 57 0
      0 0 0 0
      pair_query1910.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0057
        1910 57 16 1 13 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 57 50
        129 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 0 50
        145 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 57 40
        145 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 0 40
        129 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0124 :
    rowColumnCheck integerGrams directData pair1910 124 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0124
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0124
      40 50 1 58 0
      0 0 0 0
      pair_query1910.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0124
        1910 124 16 1 13 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 58 50
        137 2 19 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 1 50
        153 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 58 40
        153 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 1 40
        137 2 23 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3408 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0190 :
    rowColumnCheck integerGrams directData pair1910 190 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0190
      40 50 2 59 0
      0 0 0 0
      pair_query1910.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0190
        1910 190 16 1 13 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 59 50
        9 2 19 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 2 50
        25 2 23 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2739 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 59 40
        25 2 19 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 2 40
        9 2 23 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0255 :
    rowColumnCheck integerGrams directData pair1910 255 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0255
      40 50 3 60 0
      0 0 0 0
      pair_query1910.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0255
        1910 255 16 1 13 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 60 50
        1 1 13 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 3 50
        17 1 23 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0923 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 60 40
        17 1 13 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 3 40
        1 1 23 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0923 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0319 :
    rowColumnCheck integerGrams directData pair1910 319 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0319
      40 50 4 61 0
      0 0 0 0
      pair_query1910.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0319
        1910 319 16 1 13 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 61 50
        133 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2684 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 61 4 50
        149 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2741 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 61 40
        149 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query4127
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 4 40
        133 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0562 :
    rowColumnCheck integerGrams directData pair1910 562 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0562
      40 50 8 62 0
      0 0 0 0
      pair_query1910.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0562
        1910 562 16 1 13 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 62 50
        197 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2688 ordered_query4204
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 62 8 50
        213 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2742 ordered_query0586
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 8 62 40
        213 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3358 ordered_query4194
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 62 8 40
        197 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3412 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_0789 :
    rowColumnCheck integerGrams directData pair1910 789 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair0789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair0789
      40 50 12 63 0
      0 0 0 0
      pair_query1910.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair0789
        1910 789 16 1 13 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 63 50
        193 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2692 ordered_query4271
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 63 12 50
        209 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2743 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 63 40
        209 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query4261
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 63 12 40
        193 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3413 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_1000 :
    rowColumnCheck integerGrams directData pair1910 1000 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair1000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair1000
      40 50 16 64 0
      0 0 0 0
      pair_query1910.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair1000
        1910 1000 16 1 13 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 64 50
        131 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2696 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 64 16 50
        147 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2744 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 64 40
        147 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query4328
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 16 40
        131 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_1330 :
    rowColumnCheck integerGrams directData pair1910 1330 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair1330
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair1330
      40 50 23 65 0
      0 0 0 0
      pair_query1910.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair1330
        1910 1330 16 1 13 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 23 65 50
        163 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2703 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 65 23 50
        179 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2745 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 65 40
        179 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query4395
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 23 40
        163 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query1581
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_1611 :
    rowColumnCheck integerGrams directData pair1910 1611 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair1611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair1611
      40 50 30 66 0
      0 0 0 0
      pair_query1910.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair1611
        1910 1611 16 1 13 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 30 66 50
        161 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2710 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 66 30 50
        177 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2746 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 66 40
        177 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query4462
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 30 40
        161 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query2050
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1910_1823 :
    rowColumnCheck integerGrams directData pair1910 1823 = true := by
  apply row_decoded_column integerGrams directData pair1910 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1910 pair1823
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1910 pair1823
      40 50 37 47 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1910.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1910 pair1823
        1910 1823 16 1 13 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1910 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 47 50
        128 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2717 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 37 50
        144 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2727 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 47 40
        144 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3387 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 37 40
        128 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
