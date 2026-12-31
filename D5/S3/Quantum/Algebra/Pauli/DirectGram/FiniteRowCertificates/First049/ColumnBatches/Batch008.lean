/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch008.coefficient_2116_0105
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2116_0105 :
    rowColumnCheck integerGrams directData pair2116 105 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0105
      49 58 1 39 0
      0 0 0 0
      pair_query2116.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0105
        2116 105 129 2 12 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 39 58
        145 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 1 58
        16 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 39 49
        16 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 1 49
        145 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_0169 :
    rowColumnCheck integerGrams directData pair2116 169 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0169
      49 58 2 38 0
      0 0 0 0
      pair_query2116.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0169
        2116 169 129 2 12 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 38 58
        17 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 2 58
        144 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 38 49
        144 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 2 49
        17 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_0232 :
    rowColumnCheck integerGrams directData pair2116 232 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0232
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0232
      49 58 3 37 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2116.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0232
        2116 232 129 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 37 58
        25 2 18 20 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 3 58
        152 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 37 49
        152 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 3 49
        25 2 25 9 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2116_0482 :
    rowColumnCheck integerGrams directData pair2116 482 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0482
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0482
      49 58 7 41 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0482
        2116 482 129 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 41 58
        29 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 7 58
        156 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 41 49
        156 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 7 49
        29 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_0713 :
    rowColumnCheck integerGrams directData pair2116 713 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0713
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0713
      49 58 11 42 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0713
        2116 713 129 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 42 58
        93 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 11 58
        220 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 42 49
        220 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 11 49
        93 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3928 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_0928 :
    rowColumnCheck integerGrams directData pair2116 928 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0928
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0928
      49 58 15 43 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0928
        2116 928 129 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 43 58
        89 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query2939
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 15 58
        216 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query1063
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 15 43 49
        216 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3901 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 43 15 49
        89 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3929 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_1127 :
    rowColumnCheck integerGrams directData pair2116 1127 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1127
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1127
      49 58 19 44 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1127
        2116 1127 129 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 44 58
        27 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 19 58
        154 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 44 49
        154 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 19 49
        27 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_1436 :
    rowColumnCheck integerGrams directData pair2116 1436 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1436
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1436
      49 58 26 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1436
        2116 1436 129 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 45 58
        59 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 26 58
        186 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 45 49
        186 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 26 49
        59 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_1696 :
    rowColumnCheck integerGrams directData pair2116 1696 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1696
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1696
      49 58 33 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1696
        2116 1696 129 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 46 58
        57 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 33 58
        184 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 46 49
        184 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3919 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 33 49
        57 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3932 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_2081 :
    rowColumnCheck integerGrams directData pair2116 2081 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2081
      49 58 47 60 0
      0 0 0 0
      pair_query2116.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2081
        2116 2081 129 2 12 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 60 58
        136 1 18 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 47 58
        9 2 22 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 60 49
        9 2 25 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 47 49
        136 1 29 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1168 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_2099 :
    rowColumnCheck integerGrams directData pair2116 2099 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2099
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2099
      49 58 48 59 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2116.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2099
        2116 2099 129 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 59 58
        128 1 28 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 48 58
        1 1 22 21 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 59 49
        1 1 31 32 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3934 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 48 49
        128 1 39 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3945 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2116_2116 :
    rowColumnCheck integerGrams directData pair2116 2116 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2116
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2116
      49 58 49 58 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2116.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2116
        2116 2116 129 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 58 58
        0 0 49 58 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 49 58
        129 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 58 49
        129 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 49 49
        0 0 58 49 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3935 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2116_2132 :
    rowColumnCheck integerGrams directData pair2116 2132 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2132
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2132
      49 58 50 57 0
      0 0 0 0
      pair_query2116.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2132
        2116 2132 129 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 57 58
        8 1 28 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 50 58
        137 2 21 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 57 49
        137 2 26 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3936 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 50 49
        8 1 19 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0037 :
    rowColumnCheck integerGrams directData pair2117 37 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0037
      49 59 0 37 0
      0 0 0 0
      pair_query2117.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0037
        2117 37 1 1 12 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 37 59
        153 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 0 59
        152 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 37 49
        152 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 0 49
        153 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0104 :
    rowColumnCheck integerGrams directData pair2117 104 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0104
      49 59 1 38 0
      0 0 0 0
      pair_query2117.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0104
        2117 104 1 1 12 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 38 59
        145 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 1 59
        144 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 38 49
        144 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 1 49
        145 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0170 :
    rowColumnCheck integerGrams directData pair2117 170 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0170
      49 59 2 39 0
      0 0 0 0
      pair_query2117.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0170
        2117 170 1 1 12 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 39 59
        17 1 12 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 2 59
        16 1 22 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 39 49
        16 1 12 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 2 49
        17 1 32 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0235 :
    rowColumnCheck integerGrams directData pair2117 235 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0235
      49 59 3 40 0
      0 0 0 0
      pair_query2117.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0235
        2117 235 1 1 12 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 40 59
        25 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 3 59
        24 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 40 49
        24 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 3 49
        25 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0299 :
    rowColumnCheck integerGrams directData pair2117 299 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0299
      49 59 4 41 0
      0 0 0 0
      pair_query2117.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0299
        2117 299 1 1 12 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 41 59
        157 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 4 59
        156 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 41 49
        156 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 4 49
        157 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0542 :
    rowColumnCheck integerGrams directData pair2117 542 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0542
      49 59 8 42 0
      0 0 0 0
      pair_query2117.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0542
        2117 542 1 1 12 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 42 59
        221 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 8 59
        220 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 42 49
        220 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 8 49
        221 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0769 :
    rowColumnCheck integerGrams directData pair2117 769 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0769
      49 59 12 43 0
      0 0 0 0
      pair_query2117.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0769
        2117 769 1 1 12 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 43 59
        217 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 12 59
        216 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 43 49
        216 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 12 49
        217 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
