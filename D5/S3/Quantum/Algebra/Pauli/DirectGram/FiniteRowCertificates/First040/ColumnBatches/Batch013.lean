/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch013.coefficient_1918_0049
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1918_0049 :
    rowColumnCheck integerGrams directData pair1918 49 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0049
    49 pair_query0049.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0049
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0049
      40 58 0 49 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1918.permutations pair_query0049.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0049
        1918 49 153 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0049
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 49 58
        129 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 0 58
        24 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 49 40
        24 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3886 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 0 40
        129 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3935 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1918_0116 :
    rowColumnCheck integerGrams directData pair1918 116 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0116
    116 pair_query0116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0116
      40 58 1 50 0
      0 0 0 0
      pair_query1918.permutations pair_query0116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0116
        1918 116 153 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0116
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 50 58
        137 2 19 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 1 58
        16 1 33 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 50 40
        16 1 11 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 1 40
        137 2 26 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3936 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1918_0178 :
    rowColumnCheck integerGrams directData pair1918 178 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0178
    178 pair_query0178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0178
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0178
      40 58 2 47 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1918.permutations pair_query0178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0178
        1918 178 153 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0178
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 47 58
        9 2 19 20 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 2 58
        144 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 47 40
        144 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 2 40
        9 2 25 8 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1918_0243 :
    rowColumnCheck integerGrams directData pair1918 243 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0243
    243 pair_query0243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0243
      40 58 3 48 0
      0 0 0 0
      pair_query1918.permutations pair_query0243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0243
        1918 243 153 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0243
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 48 58
        1 1 13 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 3 58
        152 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2728 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 48 40
        152 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 3 40
        1 1 31 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1243 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1918_0432 :
    rowColumnCheck integerGrams directData pair1918 432 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0432
    432 pair_query0432.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0432
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0432
      40 58 6 51 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query0432.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0432
        1918 432 153 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0432
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 6 51 58
        13 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2686 ordered_query3475
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 6 58
        148 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query0460
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 6 51 40
        148 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3892 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 51 6 40
        13 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3937 ordered_query0442
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_0667 :
    rowColumnCheck integerGrams directData pair1918 667 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0667
    667 pair_query0667.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0667
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0667
      40 58 10 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query0667.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0667
        1918 667 153 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0667
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 10 52 58
        77 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2690 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 10 58
        212 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0728
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 10 52 40
        212 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3896 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 10 40
        77 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query0710
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_0886 :
    rowColumnCheck integerGrams directData pair1918 886 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair0886
    886 pair_query0886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair0886
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair0886
      40 58 14 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query0886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair0886
        1918 886 153 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query0886
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 14 53 58
        73 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2694 ordered_query3609
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 14 58
        208 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query0996
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 14 53 40
        208 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3900 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 53 14 40
        73 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3939 ordered_query0978
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_1089 :
    rowColumnCheck integerGrams directData pair1918 1089 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1089
    1089 pair_query1089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1089
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1089
      40 58 18 54 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query1089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1089
        1918 1089 153 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1089
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 18 54 58
        11 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2698 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 18 58
        146 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 54 40
        146 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3904 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 18 40
        11 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query1246
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_1405 :
    rowColumnCheck integerGrams directData pair1918 1405 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1405
    1405 pair_query1405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1405
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1405
      40 58 25 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query1405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1405
        1918 1405 153 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1405
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 25 55 58
        43 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2705 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 25 58
        178 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2735 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 55 40
        178 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 25 40
        43 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query1715
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_1672 :
    rowColumnCheck integerGrams directData pair1918 1672 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1672
    1672 pair_query1672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1672
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1672
      40 58 32 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1918.permutations pair_query1672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1672
        1918 1672 153 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1672
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 32 56 58
        41 3 10 15 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2712 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 32 58
        176 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 56 40
        176 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3918 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 32 40
        41 3 16 3 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query2184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1918_1835 :
    rowColumnCheck integerGrams directData pair1918 1835 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1835
    1835 pair_query1835.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1835
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1835
      40 58 37 59 0
      0 0 0 0
      pair_query1918.permutations pair_query1835.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1835
        1918 1835 153 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1835
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 59 58
        128 1 17 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 37 58
        25 2 23 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2739 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 59 40
        25 2 25 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 37 40
        128 1 39 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1567 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1918_1865 :
    rowColumnCheck integerGrams directData pair1918 1865 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1865
    1865 pair_query1865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1865
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1865
      40 58 38 60 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1918.permutations pair_query1865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1865
        1918 1865 153 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1865
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 60 58
        136 1 37 39 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2718 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 38 58
        17 1 23 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0941 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 60 40
        17 1 31 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3924 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 38 40
        136 1 29 27 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3946 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1187 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1918_1890 :
    rowColumnCheck integerGrams directData pair1918 1890 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1890
    1890 pair_query1890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1890
      40 58 39 57 0
      0 0 0 0
      pair_query1918.permutations pair_query1890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1890
        1918 1890 153 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1890
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 57 58
        8 1 37 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 39 58
        145 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 57 40
        145 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 39 40
        8 1 19 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0787 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1918_1918 :
    rowColumnCheck integerGrams directData pair1918 1918 = true := by
  apply row_decoded_column integerGrams directData pair1918 pair1918
    1918 pair_query1918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1918 pair1918
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1918 pair1918
      40 58 40 58 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1918.permutations pair_query1918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1918 pair1918
        1918 1918 153 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1918 pair_query1918
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 58 58
        0 0 40 58 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 40 58
        153 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 58 40
        153 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 40 40
        0 0 58 40 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3926 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1919_0048 :
    rowColumnCheck integerGrams directData pair1919 48 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0048
    48 pair_query0048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0048
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0048
      40 59 0 48 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1919.permutations pair_query0048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0048
        1919 48 25 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0048
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 48 59
        129 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 0 59
        152 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2728 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 48 40
        152 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 0 40
        129 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1919_0113 :
    rowColumnCheck integerGrams directData pair1919 113 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0113
    113 pair_query0113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0113
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0113
      40 59 1 47 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1919.permutations pair_query0113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0113
        1919 113 25 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0113
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 47 59
        137 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2681 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 1 59
        144 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2727 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 47 40
        144 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3954 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 1 40
        137 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4000 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1919_0181 :
    rowColumnCheck integerGrams directData pair1919 181 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0181
    181 pair_query0181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0181
      40 59 2 50 0
      0 0 0 0
      pair_query1919.permutations pair_query0181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0181
        1919 181 25 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0181
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 50 59
        9 2 19 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 2 59
        16 1 33 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 50 40
        16 1 12 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 2 40
        9 2 26 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1919_0244 :
    rowColumnCheck integerGrams directData pair1919 244 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0244
    244 pair_query0244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0244
      40 59 3 49 0
      0 0 0 0
      pair_query1919.permutations pair_query0244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0244
        1919 244 25 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0244
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 49 59
        1 1 13 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 3 59
        24 2 27 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 49 40
        24 2 18 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 3 40
        1 1 32 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1919_0371 :
    rowColumnCheck integerGrams directData pair1919 371 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0371
    371 pair_query0371.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0371
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0371
      40 59 5 51 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query0371.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0371
        1919 371 25 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0371
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 51 59
        141 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2685 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 5 59
        148 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2731 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 51 40
        148 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3958 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 5 40
        141 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4004 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1919_0610 :
    rowColumnCheck integerGrams directData pair1919 610 = true := by
  apply row_decoded_column integerGrams directData pair1919 pair0610
    610 pair_query0610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1919 pair0610
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1919 pair0610
      40 59 9 52 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1919.permutations pair_query0610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1919 pair0610
        1919 610 25 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1919 pair_query0610
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 52 59
        205 3 10 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2689 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 9 59
        212 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 52 40
        212 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3962 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 9 40
        205 3 16 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4005 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
