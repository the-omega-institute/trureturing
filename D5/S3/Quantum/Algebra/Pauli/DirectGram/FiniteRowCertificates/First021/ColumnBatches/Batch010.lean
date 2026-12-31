/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch010.coefficient_1210_0527
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1210_0527 :
    rowColumnCheck integerGrams directData pair1210 527 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0527
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0527
      21 34 8 27 0
      0 0 0 0
      pair_query1210.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0527
        1210 527 98 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 27 34
        2 1 15 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 8 34
        96 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 27 21
        96 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 8 21
        2 1 34 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1365 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_0749 :
    rowColumnCheck integerGrams directData pair1210 749 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0749
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0749
      21 34 12 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1210.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0749
        1210 749 98 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 23 34
        6 2 18 20 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 12 34
        100 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 23 21
        100 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2290 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 12 21
        6 2 25 9 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2301 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1210_0804 :
    rowColumnCheck integerGrams directData pair1210 804 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0804
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0804
      21 34 13 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0804
        1210 804 98 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 24 34
        14 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 13 34
        108 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0905
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 13 24 21
        108 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2291 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 13 21
        14 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2302 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0858 :
    rowColumnCheck integerGrams directData pair1210 858 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0858
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0858
      21 34 14 25 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0858
        1210 858 98 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 25 34
        142 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 14 34
        236 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 25 21
        236 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2292 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 14 21
        142 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2303 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0911 :
    rowColumnCheck integerGrams directData pair1210 911 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0911
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0911
      21 34 15 26 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0911
        1210 911 98 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 26 34
        134 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 15 34
        228 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1039
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 15 26 21
        228 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2293 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 15 21
        134 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0972 :
    rowColumnCheck integerGrams directData pair1210 972 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0972
      21 34 16 36 0
      0 0 0 0
      pair_query1210.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0972
        1210 972 98 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 36 34
        68 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 16 34
        38 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 36 21
        38 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 16 21
        68 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_1165 :
    rowColumnCheck integerGrams directData pair1210 1165 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1165
    1165 pair_query1165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1165
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1165
      21 34 20 35 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1210.permutations pair_query1165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1165
        1210 1165 98 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1165
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 35 34
        64 1 24 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 20 34
        34 1 25 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 35 21
        34 1 34 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 20 21
        64 1 36 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1210_1210 :
    rowColumnCheck integerGrams directData pair1210 1210 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1210
    1210 pair_query1210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1210
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1210
      21 34 21 34 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1210.permutations pair_query1210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1210
        1210 1210 98 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1210
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 34 34
        0 0 21 34 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 21 34
        98 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 34 21
        98 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 21 21
        0 0 34 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2299 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1210_1251 :
    rowColumnCheck integerGrams directData pair1210 1251 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1251
    1251 pair_query1251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1251
      21 34 22 30 0
      0 0 0 0
      pair_query1210.permutations pair_query1251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1251
        1210 1251 98 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1251
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 30 34
        4 1 24 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 22 34
        102 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 30 21
        102 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 22 21
        4 1 16 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_1980 :
    rowColumnCheck integerGrams directData pair1210 1980 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1980
    1980 pair_query1980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1980
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1980
      21 34 43 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query1980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1980
        1210 1980 98 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1980
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 45 34
        7 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1450 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 43 34
        101 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2915
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 43 45 21
        101 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2321 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 43 21
        7 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2323 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_2175 :
    rowColumnCheck integerGrams directData pair1210 2175 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair2175
    2175 pair_query2175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2175
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair2175
      21 34 53 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query2175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair2175
        1210 2175 98 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query2175
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 55 34
        23 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3719
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 53 34
        117 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3585
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 53 55 21
        117 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2331 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 55 53 21
        23 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2333 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_2270 :
    rowColumnCheck integerGrams directData pair1210 2270 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair2270
    2270 pair_query2270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2270
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair2270
      21 34 63 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query2270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair2270
        1210 2270 98 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query2270
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 65 34
        22 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4389
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 63 34
        116 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4255
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 63 65 21
        116 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2341 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 65 63 21
        22 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2343 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1211_0023 :
    rowColumnCheck integerGrams directData pair1211 23 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0023
      21 35 0 23 0
      0 0 0 0
      pair_query1211.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0023
        1211 23 34 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 23 35
        70 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 0 35
        100 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 23 21
        100 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2345 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 0 21
        70 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0090 :
    rowColumnCheck integerGrams directData pair1211 90 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0090
      21 35 1 24 0
      0 0 0 0
      pair_query1211.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0090
        1211 90 34 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 24 35
        78 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 1 35
        108 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0102
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 1 24 21
        108 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2346 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 1 21
        78 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2369 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0156 :
    rowColumnCheck integerGrams directData pair1211 156 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0156
      21 35 2 25 0
      0 0 0 0
      pair_query1211.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0156
        1211 156 34 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 25 35
        206 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 2 35
        236 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 25 21
        236 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2347 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 2 21
        206 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2370 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0221 :
    rowColumnCheck integerGrams directData pair1211 221 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0221
      21 35 3 26 0
      0 0 0 0
      pair_query1211.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0221
        1211 221 34 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 26 35
        198 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 3 35
        228 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0236
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 3 26 21
        228 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2348 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 3 21
        198 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0285 :
    rowColumnCheck integerGrams directData pair1211 285 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0285
      21 35 4 27 0
      0 0 0 0
      pair_query1211.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0285
        1211 285 34 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 27 35
        66 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 4 35
        96 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 27 21
        96 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 4 21
        66 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0528 :
    rowColumnCheck integerGrams directData pair1211 528 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0528
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0528
      21 35 8 28 0
      0 0 0 0
      pair_query1211.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0528
        1211 528 34 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 28 35
        2 1 15 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 8 35
        32 1 35 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 28 21
        32 1 15 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 8 21
        2 1 35 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0755 :
    rowColumnCheck integerGrams directData pair1211 755 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0755
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0755
      21 35 12 29 0
      0 0 0 0
      pair_query1211.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0755
        1211 755 34 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 29 35
        6 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 12 35
        36 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 29 21
        36 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 12 21
        6 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0966 :
    rowColumnCheck integerGrams directData pair1211 966 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0966
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0966
      21 35 16 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1211.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0966
        1211 966 34 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 30 35
        68 1 14 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 16 35
        102 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 30 21
        102 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2361 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 16 21
        68 1 16 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2375 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0644 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
