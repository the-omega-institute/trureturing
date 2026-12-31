/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch023
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch023.coefficient_1285_1938
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1285_1938 :
    rowColumnCheck integerGrams directData pair1285 1938 = true := by
  apply row_decoded_column integerGrams directData pair1285 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1285 pair1938
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1285 pair1938
      22 64 41 52 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1285.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1285 pair1938
        1285 1938 80 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1285 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 52 64
        71 3 4 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1515 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 41 64
        23 3 4 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1526 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 52 22
        23 3 17 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4329 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 41 22
        71 3 17 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4340 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1285_1962 :
    rowColumnCheck integerGrams directData pair1285 1962 = true := by
  apply row_decoded_column integerGrams directData pair1285 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1285 pair1962
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1285 pair1962
      22 64 42 51 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1285.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1285 pair1962
        1285 1962 80 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1285 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 51 64
        7 3 4 14 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1516 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 42 64
        87 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 51 22
        87 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4330 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 42 22
        7 3 17 9 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4339 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1285_1982 :
    rowColumnCheck integerGrams directData pair1285 1982 = true := by
  apply row_decoded_column integerGrams directData pair1285 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1285 pair1982
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1285 pair1982
      22 64 43 47 0
      0 0 0 0
      pair_query1285.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1285 pair1982
        1285 1982 80 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1285 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 47 64
        3 2 7 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1517 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 43 64
        83 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1521 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 47 22
        83 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 43 22
        3 2 25 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1286_0792 :
    rowColumnCheck integerGrams directData pair1286 792 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair0792
    792 pair_query0792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair0792
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair0792
      22 65 12 66 0
      0 0 0 0
      pair_query1286.permutations pair_query0792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair0792
        1286 792 112 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query0792
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 66 65
        2 1 16 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 12 65
        114 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 66 22
        114 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 12 22
        2 1 29 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1166 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1286_1286 :
    rowColumnCheck integerGrams directData pair1286 1286 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1286
    1286 pair_query1286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1286
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1286
      22 65 22 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1286.permutations pair_query1286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1286
        1286 1286 112 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1286
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 65 65
        0 0 22 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 22 65
        112 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1539 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 65 22
        112 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 22 22
        0 0 65 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4377 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1286_1572 :
    rowColumnCheck integerGrams directData pair1286 1572 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1572
    1572 pair_query1572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1572
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1572
      22 65 29 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1286.permutations pair_query1572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1572
        1286 1572 112 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1572
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 64 65
        32 1 36 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 29 65
        80 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1538 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 64 22
        80 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 29 22
        32 1 29 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1186 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1286_1608 :
    rowColumnCheck integerGrams directData pair1286 1608 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1608
    1608 pair_query1608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1608
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1608
      22 65 30 63 0
      0 0 0 0
      pair_query1286.permutations pair_query1608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1608
        1286 1608 112 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1608
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 63 65
        98 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 30 65
        18 2 7 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 63 22
        18 2 18 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 30 22
        98 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1286_1745 :
    rowColumnCheck integerGrams directData pair1286 1745 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1745
    1745 pair_query1745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1745
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1745
      22 65 34 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1286.permutations pair_query1745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1745
        1286 1745 112 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1745
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 62 65
        102 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 34 65
        22 3 4 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1536 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 62 22
        22 3 12 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 34 22
        102 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1286_1776 :
    rowColumnCheck integerGrams directData pair1286 1776 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1776
    1776 pair_query1776.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1776
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1776
      22 65 35 61 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1286.permutations pair_query1776.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1776
        1286 1776 112 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1776
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 61 65
        38 2 23 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 35 65
        86 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1535 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 61 22
        86 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4390 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 35 22
        38 2 16 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4416 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1286_1803 :
    rowColumnCheck integerGrams directData pair1286 1803 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1803
    1803 pair_query1803.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1803
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1803
      22 65 36 57 0
      0 0 0 0
      pair_query1286.permutations pair_query1803.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1803
        1286 1803 112 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1803
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 57 65
        34 1 26 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 36 65
        82 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1531 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 57 22
        82 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4391 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 36 22
        34 1 19 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0796 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1286_1991 :
    rowColumnCheck integerGrams directData pair1286 1991 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair1991
    1991 pair_query1991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair1991
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair1991
      22 65 43 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1286.permutations pair_query1991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair1991
        1286 1991 112 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query1991
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 56 65
        3 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1517 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 43 65
        115 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 56 22
        115 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 43 22
        3 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1286_2054 :
    rowColumnCheck integerGrams directData pair1286 2054 = true := by
  apply row_decoded_column integerGrams directData pair1286 pair2054
    2054 pair_query2054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1286 pair2054
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1286 pair2054
      22 65 46 53 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1286.permutations pair_query2054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1286 pair2054
        1286 2054 112 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1286 pair_query2054
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 53 65
        99 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1520 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 46 65
        19 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 53 22
        19 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 46 22
        99 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4408 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1287_0791 :
    rowColumnCheck integerGrams directData pair1287 791 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair0791
    791 pair_query0791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair0791
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair0791
      22 66 12 65 0
      0 0 0 0
      pair_query1287.permutations pair_query0791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair0791
        1287 791 114 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query0791
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 65 66
        2 1 16 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 12 66
        112 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1539 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 65 22
        112 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 12 22
        2 1 39 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1287_1287 :
    rowColumnCheck integerGrams directData pair1287 1287 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1287
    1287 pair_query1287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1287
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1287
      22 66 22 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1287.permutations pair_query1287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1287
        1287 1287 114 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1287
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 66 66
        0 0 22 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 22 66
        114 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 66 22
        114 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 22 22
        0 0 66 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4444 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1287_1328 :
    rowColumnCheck integerGrams directData pair1287 1328 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1328
    1328 pair_query1328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1328
      22 66 23 63 0
      0 0 0 0
      pair_query1287.permutations pair_query1328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1328
        1287 1328 114 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1328
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 63 66
        96 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 23 66
        18 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 63 22
        18 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 23 22
        96 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1287_1493 :
    rowColumnCheck integerGrams directData pair1287 1493 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1493
    1493 pair_query1493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1493
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1493
      22 66 27 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1287.permutations pair_query1493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1493
        1287 1493 114 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1493
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 62 66
        100 2 27 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 27 66
        22 3 4 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1536 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 62 22
        22 3 13 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4449 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 27 22
        100 2 16 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4484 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1287_1531 :
    rowColumnCheck integerGrams directData pair1287 1531 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1531
    1531 pair_query1531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1531
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1531
      22 66 28 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1287.permutations pair_query1531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1531
        1287 1531 114 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1531
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 61 66
        36 2 27 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 28 66
        86 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 61 22
        86 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4450 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 28 22
        36 2 16 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4483 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1287_1565 :
    rowColumnCheck integerGrams directData pair1287 1565 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1565
    1565 pair_query1565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1565
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1565
      22 66 29 57 0
      0 0 0 0
      pair_query1287.permutations pair_query1565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1565
        1287 1565 114 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1565
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 57 66
        32 1 36 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 29 66
        82 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1531 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 57 22
        82 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4451 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 29 22
        32 1 19 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0786 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1287_1810 :
    rowColumnCheck integerGrams directData pair1287 1810 = true := by
  apply row_decoded_column integerGrams directData pair1287 pair1810
    1810 pair_query1810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1287 pair1810
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1287 pair1810
      22 66 36 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1287.permutations pair_query1810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1287 pair1810
        1287 1810 114 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1287 pair_query1810
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 64 66
        34 1 26 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 36 66
        80 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1538 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 64 22
        80 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 36 22
        34 1 39 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1596 (by decide +kernel))
  · exact scalar036_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
