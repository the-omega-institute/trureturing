/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch008.coefficient_1159_0035
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1159_0035 :
    rowColumnCheck integerGrams directData pair1159 35 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0035
    35 pair_query0035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0035
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0035
      20 29 0 35 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1159.permutations pair_query0035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0035
        1159 35 100 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0035
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 35 29
        6 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 0 29
        98 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1375 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 35 20
        98 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1943 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 0 20
        6 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1978 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1159_0294 :
    rowColumnCheck integerGrams directData pair1159 294 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0294
    294 pair_query0294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0294
      20 29 4 36 0
      0 0 0 0
      pair_query1159.permutations pair_query0294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0294
        1159 294 100 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0294
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 36 29
        2 1 14 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 4 29
        102 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1376 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 36 20
        102 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 4 20
        2 1 26 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1159_0530 :
    rowColumnCheck integerGrams directData pair1159 530 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0530
    530 pair_query0530.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0530
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0530
      20 29 8 30 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1159.permutations pair_query0530.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0530
        1159 530 100 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0530
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 30 29
        66 2 19 24 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 8 29
        38 2 21 8 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 30 20
        38 2 19 24 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 8 20
        66 2 21 8 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1159_0589 :
    rowColumnCheck integerGrams directData pair1159 589 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0589
    589 pair_query0589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0589
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0589
      20 29 9 31 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query0589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0589
        1159 589 100 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0589
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 31 29
        74 3 13 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1349 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 31 9 29
        46 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1371 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 31 20
        46 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query2097
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 9 20
        74 3 15 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1974 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1159_0647 :
    rowColumnCheck integerGrams directData pair1159 647 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0647
    647 pair_query0647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0647
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0647
      20 29 10 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query0647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0647
        1159 647 100 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0647
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 32 29
        202 3 13 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1350 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 10 29
        174 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1372 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 32 20
        174 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 10 20
        202 3 15 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1975 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1159_0704 :
    rowColumnCheck integerGrams directData pair1159 704 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0704
    704 pair_query0704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0704
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0704
      20 29 11 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query0704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0704
        1159 704 100 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0704
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 33 29
        194 3 13 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1351 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 11 29
        166 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1373 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 33 20
        166 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1954 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 11 20
        194 3 15 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1976 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1159_0760 :
    rowColumnCheck integerGrams directData pair1159 760 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0760
    760 pair_query0760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0760
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0760
      20 29 12 34 0
      0 0 0 0
      pair_query1159.permutations pair_query0760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0760
        1159 760 100 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0760
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 34 29
        70 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 12 29
        34 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 34 20
        34 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 12 20
        70 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1159_0964 :
    rowColumnCheck integerGrams directData pair1159 964 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair0964
    964 pair_query0964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair0964
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair0964
      20 29 16 28 0
      0 0 0 0
      pair_query1159.permutations pair_query0964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair0964
        1159 964 100 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query0964
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 28 29
        4 1 14 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 16 29
        96 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 28 20
        96 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 16 20
        4 1 35 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1404 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1159_1159 :
    rowColumnCheck integerGrams directData pair1159 1159 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair1159
    1159 pair_query1159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1159
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair1159
      20 29 20 29 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1159.permutations pair_query1159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair1159
        1159 1159 100 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1159
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 29 29
        0 0 20 29 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 20 29
        100 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 29 20
        100 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 20 20
        0 0 29 20 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1963 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1159_1199 :
    rowColumnCheck integerGrams directData pair1159 1199 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair1199
    1199 pair_query1199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair1199
      20 29 21 23 0
      0 0 0 0
      pair_query1159.permutations pair_query1199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair1199
        1159 1199 100 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1199
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 23 29
        64 1 34 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 21 29
        36 2 25 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 23 20
        36 2 23 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 21 20
        64 1 15 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0624 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1159_1248 :
    rowColumnCheck integerGrams directData pair1159 1248 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair1248
    1248 pair_query1248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1248
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair1248
      20 29 22 27 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1159.permutations pair_query1248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair1248
        1159 1248 100 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1248
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 27 29
        68 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 22 29
        32 1 34 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 27 20
        32 1 26 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 22 20
        68 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1159_1957 :
    rowColumnCheck integerGrams directData pair1159 1957 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair1957
    1957 pair_query1957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair1957
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair1957
      20 29 42 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query1957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair1957
        1159 1957 100 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query1957
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 46 29
        67 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query3111
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 42 29
        39 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query2843
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 42 46 20
        39 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1985 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 46 42 20
        67 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1989 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1159_2162 :
    rowColumnCheck integerGrams directData pair1159 2162 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair2162
    2162 pair_query2162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair2162
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair2162
      20 29 52 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query2162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair2162
        1159 2162 100 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query2162
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 56 29
        83 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 52 29
        55 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 56 20
        55 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 52 20
        83 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1999 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1159_2267 :
    rowColumnCheck integerGrams directData pair1159 2267 = true := by
  apply row_decoded_column integerGrams directData pair1159 pair2267
    2267 pair_query2267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1159 pair2267
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1159 pair2267
      20 29 62 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1159.permutations pair_query2267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1159 pair2267
        1159 2267 100 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1159 pair_query2267
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 66 29
        82 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 62 29
        54 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query4183
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 62 66 20
        54 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2005 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 62 20
        82 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2009 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1160_0027 :
    rowColumnCheck integerGrams directData pair1160 27 = true := by
  apply row_decoded_column integerGrams directData pair1160 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0027
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1160 pair0027
      20 30 0 27 0
      0 0 0 0
      pair_query1160.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1160 pair0027
        1160 27 38 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 27 30
        6 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 0 30
        32 1 34 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 27 20
        32 1 10 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 0 20
        6 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1160_0281 :
    rowColumnCheck integerGrams directData pair1160 281 = true := by
  apply row_decoded_column integerGrams directData pair1160 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0281
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1160 pair0281
      20 30 4 23 0
      0 0 0 0
      pair_query1160.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1160 pair0281
        1160 281 38 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 23 30
        2 1 14 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 4 30
        36 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 23 20
        36 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 4 20
        2 1 30 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1160_0344 :
    rowColumnCheck integerGrams directData pair1160 344 = true := by
  apply row_decoded_column integerGrams directData pair1160 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0344
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1160 pair0344
      20 30 5 24 0
      0 0 0 0
      pair_query1160.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1160 pair0344
        1160 344 38 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 24 30
        10 2 11 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 5 30
        44 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1364 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 24 20
        44 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 5 20
        10 2 24 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1160_0406 :
    rowColumnCheck integerGrams directData pair1160 406 = true := by
  apply row_decoded_column integerGrams directData pair1160 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0406
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1160 pair0406
      20 30 6 25 0
      0 0 0 0
      pair_query1160.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1160 pair0406
        1160 406 38 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 25 30
        138 2 11 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 6 30
        172 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1365 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 25 20
        172 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2016 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 6 20
        138 2 24 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1160_0467 :
    rowColumnCheck integerGrams directData pair1160 467 = true := by
  apply row_decoded_column integerGrams directData pair1160 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1160 pair0467
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1160 pair0467
      20 30 7 26 0
      0 0 0 0
      pair_query1160.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1160 pair0467
        1160 467 38 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1160 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 26 30
        130 2 11 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1347 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 7 30
        164 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1366 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 26 20
        164 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2017 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 7 20
        130 2 24 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
