/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch007.coefficient_1204_2273
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1204_2273 :
    rowColumnCheck integerGrams directData pair1204 2273 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2273
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2273
      21 28 64 65 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2273
        1204 2273 32 1 15 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 65 28
        84 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query4383
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 64 28
        116 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4316
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 64 65 21
        116 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1940 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 65 64 21
        84 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1941 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1205_0034 :
    rowColumnCheck integerGrams directData pair1205 34 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0034
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0034
      21 29 0 34 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1205.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0034
        1205 34 36 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 34 29
        70 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 0 29
        98 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 34 21
        98 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 0 21
        70 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1205_0288 :
    rowColumnCheck integerGrams directData pair1205 288 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0288
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0288
      21 29 4 30 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1205.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0288
        1205 288 36 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 30 29
        66 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 4 29
        102 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 30 21
        102 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1947 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 4 21
        66 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1973 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1205_0351 :
    rowColumnCheck integerGrams directData pair1205 351 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0351
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0351
      21 29 5 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0351
        1205 351 36 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 31 29
        74 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1412 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 5 29
        110 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 31 21
        110 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1948 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 5 21
        74 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1974 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0413 :
    rowColumnCheck integerGrams directData pair1205 413 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0413
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0413
      21 29 6 32 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0413
        1205 413 36 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 32 29
        202 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1413 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 6 29
        238 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 32 21
        238 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1949 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 6 21
        202 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0474 :
    rowColumnCheck integerGrams directData pair1205 474 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0474
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0474
      21 29 7 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0474
        1205 474 36 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 33 29
        194 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1414 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 7 29
        230 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0498
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 7 33 21
        230 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1950 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 7 21
        194 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1976 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0536 :
    rowColumnCheck integerGrams directData pair1205 536 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0536
      21 29 8 36 0
      0 0 0 0
      pair_query1205.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0536
        1205 536 36 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 36 29
        2 1 15 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 8 29
        38 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 36 21
        38 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 8 21
        2 1 26 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1045 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_0761 :
    rowColumnCheck integerGrams directData pair1205 761 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0761
      21 29 12 35 0
      0 0 0 0
      pair_query1205.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0761
        1205 761 36 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 35 29
        6 2 18 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 12 29
        34 1 25 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 35 21
        34 1 16 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 12 21
        6 2 23 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_0963 :
    rowColumnCheck integerGrams directData pair1205 963 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0963
      21 29 16 27 0
      0 0 0 0
      pair_query1205.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0963
        1205 963 36 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 27 29
        68 1 14 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 16 29
        96 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 27 21
        96 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 16 21
        68 1 35 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1404 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_1153 :
    rowColumnCheck integerGrams directData pair1205 1153 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1153
      21 29 20 23 0
      0 0 0 0
      pair_query1205.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1153
        1205 1153 36 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 23 29
        64 1 24 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 20 29
        100 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 23 21
        100 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 20 21
        64 1 15 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_1205 :
    rowColumnCheck integerGrams directData pair1205 1205 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1205
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1205
      21 29 21 29 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1205.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1205
        1205 1205 36 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 29 29
        0 0 21 29 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 21 29
        36 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 29 21
        36 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 21 21
        0 0 29 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1964 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1205_1249 :
    rowColumnCheck integerGrams directData pair1205 1249 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1249
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1249
      21 29 22 28 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1205.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1249
        1205 1249 36 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 28 29
        4 1 24 25 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 22 29
        32 1 35 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 28 21
        32 1 26 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 22 21
        4 1 35 34 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1205_1932 :
    rowColumnCheck integerGrams directData pair1205 1932 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1932
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1932
      21 29 41 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1932
        1205 1932 36 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 46 29
        67 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1448 ordered_query3111
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 41 29
        103 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2776
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 41 46 21
        103 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1984 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 46 41 21
        67 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1989 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_2147 :
    rowColumnCheck integerGrams directData pair1205 2147 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair2147
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair2147
      21 29 51 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair2147
        1205 2147 36 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 56 29
        83 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 51 29
        119 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 56 21
        119 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1994 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 51 21
        83 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1999 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_2262 :
    rowColumnCheck integerGrams directData pair1205 2262 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair2262
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair2262
      21 29 61 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair2262
        1205 2262 36 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 66 29
        82 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1468 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 61 29
        118 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 66 21
        118 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2004 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 61 21
        82 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2009 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1206_0028 :
    rowColumnCheck integerGrams directData pair1206 28 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0028
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0028
      21 30 0 28 0
      0 0 0 0
      pair_query1206.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0028
        1206 28 102 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 28 30
        70 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 0 30
        32 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 28 21
        32 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 0 21
        70 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0287 :
    rowColumnCheck integerGrams directData pair1206 287 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0287
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0287
      21 30 4 29 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1206.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0287
        1206 287 102 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 29 30
        66 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 4 30
        36 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 29 21
        36 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2014 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 4 21
        66 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2039 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1206_0523 :
    rowColumnCheck integerGrams directData pair1206 523 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0523
      21 30 8 23 0
      0 0 0 0
      pair_query1206.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0523
        1206 523 102 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 23 30
        2 1 15 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 8 30
        100 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 23 21
        100 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 8 21
        2 1 30 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0582 :
    rowColumnCheck integerGrams directData pair1206 582 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0582
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0582
      21 30 9 24 0
      0 0 0 0
      pair_query1206.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0582
        1206 582 102 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 24 30
        10 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 9 30
        108 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 24 21
        108 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 9 21
        10 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
