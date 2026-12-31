/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch012.coefficient_0274_0522
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0274_0522 :
    rowColumnCheck integerGrams directData pair0274 522 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair0522
      4 16 8 22 0
      0 0 0 0
      pair_query0274.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair0522
        274 522 6 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 22 16
        64 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 8 16
        70 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 22 4
        70 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 8 4
        64 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0274_0747 :
    rowColumnCheck integerGrams directData pair0274 747 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair0747
      4 16 12 21 0
      0 0 0 0
      pair_query0274.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair0747
        274 747 6 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 21 16
        68 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 12 16
        66 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 21 4
        66 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 12 4
        68 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0274_1299 :
    rowColumnCheck integerGrams directData pair0274 1299 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair1299
      4 16 23 34 0
      0 0 0 0
      pair_query0274.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair1299
        274 1299 6 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 34 16
        38 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 23 16
        32 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 34 4
        32 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 23 4
        38 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0274_1461 :
    rowColumnCheck integerGrams directData pair0274 1461 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair1461
      4 16 27 30 0
      0 0 0 0
      pair_query0274.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair1461
        274 1461 6 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 30 16
        34 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 27 16
        36 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 30 4
        36 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 27 4
        34 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0274_1506 :
    rowColumnCheck integerGrams directData pair0274 1506 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1506
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair1506
      4 16 28 36 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0274.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair1506
        274 1506 6 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 36 16
        98 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0296 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 28 16
        100 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 36 4
        100 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1100 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 28 4
        98 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1108 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0274_1543 :
    rowColumnCheck integerGrams directData pair0274 1543 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1543
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair1543
      4 16 29 35 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0274.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair1543
        274 1543 6 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 35 16
        102 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 29 16
        96 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 35 4
        96 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 29 4
        102 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0274_1930 :
    rowColumnCheck integerGrams directData pair0274 1930 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1930
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair1930
      4 16 41 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0274.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair1930
        274 1930 6 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 44 16
        1 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 41 16
        7 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0312 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 44 4
        7 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1113 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 41 4
        1 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0274_2145 :
    rowColumnCheck integerGrams directData pair0274 2145 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair2145
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair2145
      4 16 51 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0274.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair2145
        274 2145 6 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 54 16
        17 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 51 16
        23 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0322 ordered_query3433
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 51 54 4
        23 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1123 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 51 4
        17 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0274_2260 :
    rowColumnCheck integerGrams directData pair0274 2260 = true := by
  apply row_decoded_column integerGrams directData pair0274 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair2260
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0274 pair2260
      4 16 61 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0274.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0274 pair2260
        274 2260 6 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0274 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 64 16
        16 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 61 16
        22 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0332 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 64 4
        22 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1133 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 61 4
        16 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0275_0086 :
    rowColumnCheck integerGrams directData pair0275 86 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0086
    86 pair_query0086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0086
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0086
      4 17 1 20 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0275.permutations pair_query0086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0086
        275 86 14 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0086
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 20 17
        12 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 1 17
        2 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 20 4
        2 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1140 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 1 4
        12 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0275_0275 :
    rowColumnCheck integerGrams directData pair0275 275 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0275
    275 pair_query0275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0275
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0275
      4 17 4 17 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0275.permutations pair_query0275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0275
        275 275 14 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0275
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 17 17
        0 0 4 17 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 4 17
        14 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 17 4
        14 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1143 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 4 4
        0 0 17 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1143 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0275_0336 :
    rowColumnCheck integerGrams directData pair0275 336 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0336
    336 pair_query0336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0336
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0336
      4 17 5 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0275.permutations pair_query0336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0336
        275 336 14 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0336
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 16 17
        8 1 1 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 5 17
        6 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 16 4
        6 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 5 4
        8 1 14 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0571 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0275_0400 :
    rowColumnCheck integerGrams directData pair0275 400 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0400
    400 pair_query0400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0400
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0400
      4 17 6 19 0
      0 0 0 0
      pair_query0275.permutations pair_query0400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0400
        275 400 14 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0400
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 19 17
        136 1 1 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 6 17
        134 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 19 4
        134 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 6 4
        136 1 24 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0971 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0275_0459 :
    rowColumnCheck integerGrams directData pair0275 459 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0459
    459 pair_query0459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0459
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0459
      4 17 7 18 0
      0 0 0 0
      pair_query0275.permutations pair_query0459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0459
        275 459 14 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0459
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 18 17
        128 1 1 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 7 17
        142 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 18 4
        142 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1146 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 7 4
        128 1 34 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1371 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0275_0580 :
    rowColumnCheck integerGrams directData pair0275 580 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0580
    580 pair_query0580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0580
      4 17 9 22 0
      0 0 0 0
      pair_query0275.permutations pair_query0580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0580
        275 580 14 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0580
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 22 17
        72 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 9 17
        70 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 22 4
        70 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1148 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 9 4
        72 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0275_0801 :
    rowColumnCheck integerGrams directData pair0275 801 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair0801
    801 pair_query0801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0801
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair0801
      4 17 13 21 0
      0 0 0 0
      pair_query0275.permutations pair_query0801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair0801
        275 801 14 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0801
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 21 17
        76 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 13 17
        66 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 21 4
        66 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 13 4
        76 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0275_1342 :
    rowColumnCheck integerGrams directData pair0275 1342 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair1342
    1342 pair_query1342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair1342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair1342
      4 17 24 34 0
      0 0 0 0
      pair_query0275.permutations pair_query1342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair1342
        275 1342 14 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query1342
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 34 17
        46 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 24 17
        32 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 34 4
        32 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 24 4
        46 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0275_1462 :
    rowColumnCheck integerGrams directData pair0275 1462 = true := by
  apply row_decoded_column integerGrams directData pair0275 pair1462
    1462 pair_query1462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair1462
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0275 pair1462
      4 17 27 31 0
      0 0 0 0
      pair_query0275.permutations pair_query1462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0275 pair1462
        275 1462 14 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0275 pair_query1462
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 31 17
        34 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 27 17
        44 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 31 4
        44 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1166 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 27 4
        34 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0276_0151 :
    rowColumnCheck integerGrams directData pair0276 151 = true := by
  apply row_decoded_column integerGrams directData pair0276 pair0151
    151 pair_query0151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0151
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0276 pair0151
      4 18 2 20 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0276.permutations pair_query0151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0276 pair0151
        276 151 142 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0151
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 20 18
        140 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 2 18
        2 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 20 4
        2 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 2 4
        140 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
