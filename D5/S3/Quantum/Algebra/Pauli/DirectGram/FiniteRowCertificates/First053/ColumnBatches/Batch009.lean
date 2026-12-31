/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch009.coefficient_2185_0771
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2185_0771 :
    rowColumnCheck integerGrams directData pair2185 771 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair0771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair0771
      53 65 12 45 0
      0 0 0 0
      pair_query2185.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair0771
        2185 771 99 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 45 65
        17 1 16 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 12 65
        114 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3596 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 45 53
        114 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 12 53
        17 1 38 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1526 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2185_1267 :
    rowColumnCheck integerGrams directData pair2185 1267 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1267
    1267 pair_query1267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1267
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1267
      53 65 22 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2185.permutations pair_query1267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1267
        2185 1267 99 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1267
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 46 65
        19 2 16 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 46 22 65
        112 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3597 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 46 53
        112 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4377 ordered_query3135
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 22 53
        19 2 26 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2185_1308 :
    rowColumnCheck integerGrams directData pair2185 1308 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1308
    1308 pair_query1308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1308
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1308
      53 65 23 43 0
      0 0 0 0
      pair_query2185.permutations pair_query1308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1308
        2185 1308 99 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1308
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 43 65
        115 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3574 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 23 65
        16 1 26 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 43 53
        16 1 18 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 23 53
        115 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2185_1473 :
    rowColumnCheck integerGrams directData pair2185 1473 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1473
    1473 pair_query1473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1473
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1473
      53 65 27 42 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2185.permutations pair_query1473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1473
        2185 1473 99 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1473
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 27 42 65
        119 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3578 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 27 65
        20 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 42 53
        20 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4382 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 27 53
        119 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4397 ordered_query1862
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2185_1511 :
    rowColumnCheck integerGrams directData pair2185 1511 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1511
    1511 pair_query1511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1511
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1511
      53 65 28 41 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2185.permutations pair_query1511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1511
        2185 1511 99 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1511
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 41 65
        55 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3579 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 28 65
        84 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 41 53
        84 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 28 53
        55 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2185_1545 :
    rowColumnCheck integerGrams directData pair2185 1545 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1545
    1545 pair_query1545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1545
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1545
      53 65 29 37 0
      0 0 0 0
      pair_query2185.permutations pair_query1545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1545
        2185 1545 99 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1545
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 37 65
        51 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 29 65
        80 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 37 53
        80 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 29 53
        51 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2185_1790 :
    rowColumnCheck integerGrams directData pair2185 1790 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair1790
    1790 pair_query1790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1790
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair1790
      53 65 36 44 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2185.permutations pair_query1790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair1790
        2185 1790 99 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1790
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 44 65
        49 2 16 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3587 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 44 36 65
        82 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3595 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 44 53
        82 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4391 ordered_query3001
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 36 53
        49 2 26 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2185_2185 :
    rowColumnCheck integerGrams directData pair2185 2185 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair2185
    2185 pair_query2185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair2185
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair2185
      53 65 53 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2185.permutations pair_query2185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair2185
        2185 2185 99 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query2185
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 65 65
        0 0 53 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 65 53 65
        99 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3616 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 65 53
        99 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query4408
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 53 53
        0 0 65 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4408 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2185_2208 :
    rowColumnCheck integerGrams directData pair2185 2208 = true := by
  apply row_decoded_column integerGrams directData pair2185 pair2208
    2208 pair_query2208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair2208
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2185 pair2208
      53 65 55 63 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2185.permutations pair_query2208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2185 pair2208
        2185 2208 99 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2185 pair_query2208
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 63 65
        98 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 55 65
        1 1 26 28 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 63 53
        1 1 38 36 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 55 53
        98 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2186_0772 :
    rowColumnCheck integerGrams directData pair2186 772 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair0772
    772 pair_query0772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair0772
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair0772
      53 66 12 46 0
      0 0 0 0
      pair_query2186.permutations pair_query0772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair0772
        2186 772 97 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query0772
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 46 66
        17 1 16 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 46 12 66
        112 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3597 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 46 53
        112 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query3135
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 12 53
        17 1 39 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2186_1266 :
    rowColumnCheck integerGrams directData pair2186 1266 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1266
    1266 pair_query1266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1266
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1266
      53 66 22 45 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2186.permutations pair_query1266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1266
        2186 1266 97 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1266
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 45 66
        19 2 16 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 22 66
        114 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3596 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 45 53
        114 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 22 53
        19 2 27 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2186_1552 :
    rowColumnCheck integerGrams directData pair2186 1552 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1552
    1552 pair_query1552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1552
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1552
      53 66 29 44 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2186.permutations pair_query1552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1552
        2186 1552 97 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1552
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 44 66
        51 2 16 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3580 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 44 29 66
        82 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3595 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 44 53
        82 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4451 ordered_query3001
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 29 53
        51 2 27 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4466 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2186_1588 :
    rowColumnCheck integerGrams directData pair2186 1588 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1588
    1588 pair_query1588.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1588
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1588
      53 66 30 43 0
      0 0 0 0
      pair_query2186.permutations pair_query1588.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1588
        2186 1588 97 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1588
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 30 43 66
        113 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3581 ordered_query2947
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 30 66
        16 1 26 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 43 53
        16 1 19 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0796 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 43 30 53
        113 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4465 ordered_query2063
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2186_1725 :
    rowColumnCheck integerGrams directData pair2186 1725 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1725
    1725 pair_query1725.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1725
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1725
      53 66 34 42 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2186.permutations pair_query1725.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1725
        2186 1725 97 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1725
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 34 42 66
        117 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3585 ordered_query2880
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 34 66
        20 2 23 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 42 53
        20 2 16 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4456 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 42 34 53
        117 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4464 ordered_query2331
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2186_1756 :
    rowColumnCheck integerGrams directData pair2186 1756 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1756
    1756 pair_query1756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1756
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1756
      53 66 35 41 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2186.permutations pair_query1756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1756
        2186 1756 97 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1756
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 35 41 66
        53 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3586 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 35 66
        84 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 41 53
        84 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4457 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 35 53
        53 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4463 ordered_query2398
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2186_1783 :
    rowColumnCheck integerGrams directData pair2186 1783 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair1783
    1783 pair_query1783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1783
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair1783
      53 66 36 37 0
      0 0 0 0
      pair_query2186.permutations pair_query1783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair1783
        2186 1783 97 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1783
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 37 66
        49 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3587 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 36 66
        80 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 37 53
        80 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 36 53
        49 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2186_2186 :
    rowColumnCheck integerGrams directData pair2186 2186 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair2186
    2186 pair_query2186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair2186
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair2186
      53 66 53 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2186.permutations pair_query2186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair2186
        2186 2186 97 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query2186
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 66 66
        0 0 53 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 66 53 66
        97 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3617 ordered_query3617
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 53 66 53
        97 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4475 ordered_query4475
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 53 53
        0 0 66 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4475 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2186_2219 :
    rowColumnCheck integerGrams directData pair2186 2219 = true := by
  apply row_decoded_column integerGrams directData pair2186 pair2219
    2219 pair_query2219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair2219
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2186 pair2219
      53 66 56 63 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2186.permutations pair_query2219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2186 pair2219
        2186 2219 97 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2186 pair_query2219
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 63 66
        96 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3607 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 56 66
        1 1 26 29 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 63 53
        1 1 39 36 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 56 53
        96 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
