/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch012.coefficient_1165_0527
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1165_0527 :
    rowColumnCheck integerGrams directData pair1165 527 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0527
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0527
      20 35 8 27 0
      0 0 0 0
      pair_query1165.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0527
        1165 527 98 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 27 35
        66 2 19 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 8 35
        32 1 34 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 27 20
        32 1 15 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 8 20
        66 2 26 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1165_0749 :
    rowColumnCheck integerGrams directData pair1165 749 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0749
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0749
      20 35 12 23 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1165.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0749
        1165 749 98 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 23 35
        70 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 12 35
        36 2 25 9 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 23 20
        36 2 18 20 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 12 20
        70 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1165_0804 :
    rowColumnCheck integerGrams directData pair1165 804 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0804
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0804
      20 35 13 24 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0804
        1165 804 98 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 24 35
        78 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 13 35
        44 3 17 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1364 ordered_query0906
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 13 24 20
        44 3 12 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2358 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 13 20
        78 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2369 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1165_0858 :
    rowColumnCheck integerGrams directData pair1165 858 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0858
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0858
      20 35 14 25 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0858
        1165 858 98 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 25 35
        206 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 14 35
        172 3 17 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1365 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 25 20
        172 3 12 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2359 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 14 20
        206 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2370 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1165_0911 :
    rowColumnCheck integerGrams directData pair1165 911 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0911
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0911
      20 35 15 26 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0911
        1165 911 98 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 26 35
        198 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 15 35
        164 3 17 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1366 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 26 20
        164 3 12 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 15 20
        198 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1165_0972 :
    rowColumnCheck integerGrams directData pair1165 972 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair0972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair0972
      20 35 16 36 0
      0 0 0 0
      pair_query1165.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair0972
        1165 972 98 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 36 35
        4 1 14 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 16 35
        102 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1376 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 36 20
        102 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2361 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 16 20
        4 1 26 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1165_1165 :
    rowColumnCheck integerGrams directData pair1165 1165 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair1165
    1165 pair_query1165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1165
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair1165
      20 35 20 35 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1165.permutations pair_query1165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair1165
        1165 1165 98 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1165
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 35 35
        0 0 20 35 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 20 35
        98 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 35 20
        98 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2365 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 20 20
        0 0 35 20 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2365 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1165_1210 :
    rowColumnCheck integerGrams directData pair1165 1210 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair1210
    1210 pair_query1210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1210
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair1210
      20 35 21 34 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1165.permutations pair_query1210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair1210
        1165 1210 98 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1210
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 34 35
        64 1 34 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 21 35
        34 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 34 20
        34 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2366 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 21 20
        64 1 26 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2379 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1165_1251 :
    rowColumnCheck integerGrams directData pair1165 1251 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair1251
    1251 pair_query1251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair1251
      20 35 22 30 0
      0 0 0 0
      pair_query1165.permutations pair_query1251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair1251
        1165 1251 98 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1251
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 30 35
        68 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 22 35
        38 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 30 20
        38 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2367 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 22 20
        68 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1165_1980 :
    rowColumnCheck integerGrams directData pair1165 1980 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair1980
    1980 pair_query1980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair1980
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair1980
      20 35 43 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query1980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair1980
        1165 1980 98 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query1980
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 45 35
        71 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query3050
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 43 35
        37 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query2916
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 43 45 20
        37 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2388 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 45 43 20
        71 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2390 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1165_2175 :
    rowColumnCheck integerGrams directData pair1165 2175 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair2175
    2175 pair_query2175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair2175
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair2175
      20 35 53 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query2175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair2175
        1165 2175 98 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query2175
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 55 35
        87 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3720
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 53 35
        53 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query3586
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 53 55 20
        53 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2398 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 55 53 20
        87 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2400 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1165_2270 :
    rowColumnCheck integerGrams directData pair1165 2270 = true := by
  apply row_decoded_column integerGrams directData pair1165 pair2270
    2270 pair_query2270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1165 pair2270
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1165 pair2270
      20 35 63 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1165.permutations pair_query2270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1165 pair2270
        1165 2270 98 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1165 pair_query2270
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 65 35
        86 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query4390
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 63 35
        52 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query4256
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 63 65 20
        52 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2408 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 65 63 20
        86 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2410 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1166_0028 :
    rowColumnCheck integerGrams directData pair1166 28 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0028
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0028
      20 36 0 28 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1166.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0028
        1166 28 102 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 28 36
        6 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 0 36
        96 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 28 20
        96 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2412 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 0 20
        6 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2440 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1166_0287 :
    rowColumnCheck integerGrams directData pair1166 287 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0287
      20 36 4 29 0
      0 0 0 0
      pair_query1166.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0287
        1166 287 102 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 29 36
        2 1 14 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 4 36
        100 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 29 20
        100 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 4 20
        2 1 36 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1166_0523 :
    rowColumnCheck integerGrams directData pair1166 523 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0523
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0523
      20 36 8 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1166.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0523
        1166 523 102 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 23 36
        66 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1348 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 8 36
        36 2 25 8 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1363 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 23 20
        36 2 19 20 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2420 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 8 20
        66 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2435 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1166_0582 :
    rowColumnCheck integerGrams directData pair1166 582 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0582
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0582
      20 36 9 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1166.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0582
        1166 582 102 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 24 36
        74 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1349 ordered_query1644
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 9 36
        44 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1364 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 24 20
        44 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2421 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 24 9 20
        74 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2436 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1166_0640 :
    rowColumnCheck integerGrams directData pair1166 640 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0640
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0640
      20 36 10 25 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1166.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0640
        1166 640 102 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 25 36
        202 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1350 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 10 36
        172 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1365 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 25 20
        172 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2422 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 10 20
        202 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2437 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1166_0697 :
    rowColumnCheck integerGrams directData pair1166 697 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0697
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0697
      20 36 11 26 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1166.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0697
        1166 697 102 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 26 36
        194 3 13 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1351 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 11 36
        164 3 17 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1366 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 26 20
        164 3 13 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2423 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 11 20
        194 3 17 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2438 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1166_0753 :
    rowColumnCheck integerGrams directData pair1166 753 = true := by
  apply row_decoded_column integerGrams directData pair1166 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1166 pair0753
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1166 pair0753
      20 36 12 27 0
      0 0 0 0
      pair_query1166.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1166 pair0753
        1166 753 102 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1166 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 27 36
        70 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 12 36
        32 1 34 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 27 20
        32 1 16 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 12 20
        70 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
