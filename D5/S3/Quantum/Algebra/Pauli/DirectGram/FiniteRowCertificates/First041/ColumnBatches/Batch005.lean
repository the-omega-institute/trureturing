/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch005.coefficient_1931_0529
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Entries041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1931_0529 :
    rowColumnCheck integerGrams directData pair1931 529 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair0529
      41 45 8 29 0
      0 0 0 0
      pair_query1931.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair0529
        1931 529 38 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 29 45
        65 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 8 45
        103 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2776 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 29 41
        103 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 8 41
        65 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1931_0754 :
    rowColumnCheck integerGrams directData pair1931 754 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair0754
      41 45 12 28 0
      0 0 0 0
      pair_query1931.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair0754
        1931 754 38 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 28 45
        69 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 28 12 45
        99 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2775 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 28 41
        99 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query1917
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 12 41
        69 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1931_0970 :
    rowColumnCheck integerGrams directData pair1931 970 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair0970
      41 45 16 34 0
      0 0 0 0
      pair_query1931.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair0970
        1931 970 38 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 34 45
        7 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 16 45
        33 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2781 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 34 41
        33 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 16 41
        7 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1931_1160 :
    rowColumnCheck integerGrams directData pair1931 1160 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair1160
      41 45 20 30 0
      0 0 0 0
      pair_query1931.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair1160
        1931 1160 38 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 30 45
        3 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 20 45
        37 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2777 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 30 41
        37 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 20 41
        3 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1931_1212 :
    rowColumnCheck integerGrams directData pair1931 1212 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair1212
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair1212
      41 45 21 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1931.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair1212
        1931 1212 38 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 36 45
        67 3 10 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2768 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 21 45
        101 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2783 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 36 41
        101 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 21 41
        67 3 12 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1931_1256 :
    rowColumnCheck integerGrams directData pair1931 1256 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair1256
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair1256
      41 45 22 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1931.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair1256
        1931 1256 38 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 35 45
        71 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2769 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 35 22 45
        97 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2782 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 35 41
        97 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3037 ordered_query2386
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 22 41
        71 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3050 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1931_1931 :
    rowColumnCheck integerGrams directData pair1931 1931 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair1931
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair1931
      41 45 41 45 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1931.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair1931
        1931 1931 38 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 45 45
        0 0 41 45 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2792 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 41 45
        38 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 45 41
        38 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 41 41
        0 0 45 41 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3056 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1931_2146 :
    rowColumnCheck integerGrams directData pair1931 2146 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair2146
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair2146
      41 45 51 55 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1931.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair2146
        1931 2146 38 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 55 45
        16 1 34 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 55 51 45
        54 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2802 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 55 41
        54 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3066 ordered_query3726
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 51 41
        16 1 38 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1544 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1931_2261 :
    rowColumnCheck integerGrams directData pair1931 2261 = true := by
  apply row_decoded_column integerGrams directData pair1931 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1931 pair2261
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1931 pair2261
      41 45 61 65 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1931.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1931 pair2261
        1931 2261 38 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1931 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 65 45
        17 1 24 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2808 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0998 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 61 45
        55 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2812 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 65 41
        55 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 61 41
        17 1 28 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1154 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1932_0034 :
    rowColumnCheck integerGrams directData pair1932 34 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0034
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0034
      41 46 0 34 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1932.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0034
        1932 34 36 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 34 46
        5 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 0 46
        33 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2781 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 34 41
        33 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3082 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 0 41
        5 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3116 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1932_0288 :
    rowColumnCheck integerGrams directData pair1932 288 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0288
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0288
      41 46 4 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1932.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0288
        1932 288 36 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 30 46
        1 1 14 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 4 46
        37 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2777 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 30 41
        37 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3086 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 4 41
        1 1 19 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0764 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1932_0351 :
    rowColumnCheck integerGrams directData pair1932 351 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0351
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0351
      41 46 5 31 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1932.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0351
        1932 351 36 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 31 46
        9 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2752 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 31 5 46
        45 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2778 ordered_query0381
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 5 31 41
        45 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3087 ordered_query2118
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 5 41
        9 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3113 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1932_0413 :
    rowColumnCheck integerGrams directData pair1932 413 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0413
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0413
      41 46 6 32 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1932.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0413
        1932 413 36 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 32 46
        137 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2753 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 32 6 46
        173 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2779 ordered_query0448
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 6 32 41
        173 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3088 ordered_query2185
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 6 41
        137 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3114 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1932_0474 :
    rowColumnCheck integerGrams directData pair1932 474 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0474
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0474
      41 46 7 33 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1932.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0474
        1932 474 36 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 33 46
        129 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2754 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 33 7 46
        165 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2780 ordered_query0515
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 7 33 41
        165 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3089 ordered_query2252
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 7 41
        129 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3115 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1932_0536 :
    rowColumnCheck integerGrams directData pair1932 536 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0536
      41 46 8 36 0
      0 0 0 0
      pair_query1932.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0536
        1932 536 36 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 36 46
        65 2 19 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 8 46
        101 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2783 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 36 41
        101 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 8 41
        65 2 16 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0456 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1932_0761 :
    rowColumnCheck integerGrams directData pair1932 761 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0761
      41 46 12 35 0
      0 0 0 0
      pair_query1932.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0761
        1932 761 36 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 35 46
        69 2 18 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 35 12 46
        97 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2782 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 35 41
        97 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query2386
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 12 41
        69 2 16 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1932_0963 :
    rowColumnCheck integerGrams directData pair1932 963 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair0963
      41 46 16 27 0
      0 0 0 0
      pair_query1932.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair0963
        1932 963 36 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 27 46
        7 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 16 46
        35 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2774 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 27 41
        35 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 16 41
        7 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1932_1153 :
    rowColumnCheck integerGrams directData pair1932 1153 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair1153
      41 46 20 23 0
      0 0 0 0
      pair_query1932.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair1153
        1932 1153 36 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 23 46
        3 2 14 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 20 46
        39 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2770 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 23 41
        39 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 20 41
        3 2 19 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1932_1205 :
    rowColumnCheck integerGrams directData pair1932 1205 = true := by
  apply row_decoded_column integerGrams directData pair1932 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1932 pair1205
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1932 pair1205
      41 46 21 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1932.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1932 pair1205
        1932 1205 36 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1932 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 29 46
        67 3 10 5 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2768 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 21 46
        103 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2776 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 29 41
        103 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3103 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 21 41
        67 3 13 3 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3111 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
