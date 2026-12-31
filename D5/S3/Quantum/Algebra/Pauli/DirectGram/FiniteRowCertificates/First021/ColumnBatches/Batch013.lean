/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch013.coefficient_1215_0659
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1215_0659 :
    rowColumnCheck integerGrams directData pair1215 659 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair0659
    659 pair_query0659.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair0659
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair0659
      21 39 10 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1215.permutations pair_query0659.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair0659
        1215 659 207 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query0659
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 44 39
        138 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 10 39
        69 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 44 21
        69 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 10 21
        138 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2657 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1215_1077 :
    rowColumnCheck integerGrams directData pair1215 1077 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair1077
    1077 pair_query1077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1077
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair1077
      21 39 18 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1215.permutations pair_query1077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair1077
        1215 1077 207 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1077
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 42 39
        204 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 18 39
        3 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 42 21
        3 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 18 21
        204 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1215_1215 :
    rowColumnCheck integerGrams directData pair1215 1215 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair1215
    1215 pair_query1215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1215
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair1215
      21 39 21 39 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1215.permutations pair_query1215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair1215
        1215 1215 207 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1215
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 39 39
        0 0 21 39 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 21 39
        207 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1446 ordered_query1446
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 21 39 21
        207 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2634 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 21 21
        0 0 39 21 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2634 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1216_0715 :
    rowColumnCheck integerGrams directData pair1216 715 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair0715
    715 pair_query0715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair0715
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair0715
      21 40 11 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1216.permutations pair_query0715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair0715
        1216 715 199 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query0715
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 44 40
        130 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 11 40
        69 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 44 21
        69 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 11 21
        130 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1216_1125 :
    rowColumnCheck integerGrams directData pair1216 1125 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair1125
    1125 pair_query1125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1125
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair1125
      21 40 19 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1216.permutations pair_query1125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair1125
        1216 1125 199 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1125
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 42 40
        196 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 19 40
        3 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 42 21
        3 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 19 21
        196 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1216_1216 :
    rowColumnCheck integerGrams directData pair1216 1216 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair1216
    1216 pair_query1216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1216
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair1216
      21 40 21 40 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1216.permutations pair_query1216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair1216
        1216 1216 199 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1216
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 40 40
        0 0 21 40 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 40 21 40
        199 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1447 ordered_query1447
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 21 40 21
        199 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2701 ordered_query2701
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 21 21
        0 0 40 21 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2701 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1217_0770 :
    rowColumnCheck integerGrams directData pair1217 770 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair0770
    770 pair_query0770.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0770
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair0770
      21 41 12 44 0
      0 0 0 0
      pair_query1217.permutations pair_query0770.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair0770
        1217 770 67 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0770
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 44 41
        6 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 12 41
        69 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 44 21
        69 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 12 21
        6 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1217_0979 :
    rowColumnCheck integerGrams directData pair1217 979 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair0979
    979 pair_query0979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair0979
      21 41 16 43 0
      0 0 0 0
      pair_query1217.permutations pair_query0979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair0979
        1217 979 67 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0979
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 43 41
        68 1 14 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 16 41
        7 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 43 21
        7 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 16 21
        68 1 27 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1084 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1217_1172 :
    rowColumnCheck integerGrams directData pair1217 1172 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1172
    1172 pair_query1172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1172
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1172
      21 41 20 42 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1217.permutations pair_query1172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1172
        1217 1172 67 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1172
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 42 41
        64 1 24 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 20 41
        3 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 42 21
        3 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 20 21
        64 1 37 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1217_1217 :
    rowColumnCheck integerGrams directData pair1217 1217 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1217
    1217 pair_query1217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1217
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1217
      21 41 21 41 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1217.permutations pair_query1217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1217
        1217 1217 67 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1217
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 41 41
        0 0 21 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 21 41
        67 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 41 21
        67 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2768 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 21 21
        0 0 41 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2768 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1217_1258 :
    rowColumnCheck integerGrams directData pair1217 1258 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1258
    1258 pair_query1258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1258
      21 41 22 37 0
      0 0 0 0
      pair_query1217.permutations pair_query1258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1258
        1217 1258 67 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1258
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 37 41
        4 1 24 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 22 41
        71 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 37 21
        71 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 22 21
        4 1 17 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1217_1554 :
    rowColumnCheck integerGrams directData pair1217 1554 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1554
    1554 pair_query1554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1554
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1554
      21 41 29 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1217.permutations pair_query1554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1554
        1217 1554 67 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1554
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 46 41
        36 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 29 41
        103 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 46 21
        103 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2776 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 29 21
        36 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2793 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1217_1791 :
    rowColumnCheck integerGrams directData pair1217 1791 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1791
    1791 pair_query1791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1791
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1791
      21 41 36 45 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1217.permutations pair_query1791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1791
        1217 1791 67 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1791
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 45 41
        38 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 36 41
        101 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 45 21
        101 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2783 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 36 21
        38 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1217_2184 :
    rowColumnCheck integerGrams directData pair1217 2184 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair2184
    2184 pair_query2184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2184
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair2184
      21 41 53 64 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1217.permutations pair_query2184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair2184
        1217 2184 67 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query2184
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 64 41
        23 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 53 41
        84 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3592
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 53 64 21
        84 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2800 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 53 21
        23 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2811 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1217_2196 :
    rowColumnCheck integerGrams directData pair1217 2196 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair2196
    2196 pair_query2196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2196
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair2196
      21 41 54 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1217.permutations pair_query2196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair2196
        1217 2196 67 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query2196
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 63 41
        85 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 54 41
        22 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1470 ordered_query3659
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 54 63 21
        22 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2801 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 54 21
        85 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2810 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1218_0044 :
    rowColumnCheck integerGrams directData pair1218 44 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0044
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair0044
      21 42 0 44 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1218.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair0044
        1218 44 3 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 44 42
        70 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2990
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 0 42
        69 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 44 21
        69 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 44 0 21
        70 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2858 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1218_0973 :
    rowColumnCheck integerGrams directData pair1218 973 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0973
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair0973
      21 42 16 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1218.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair0973
        1218 973 3 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 37 42
        68 1 14 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 16 42
        71 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 37 21
        71 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2830 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 16 21
        68 1 17 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0684 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1218_1024 :
    rowColumnCheck integerGrams directData pair1218 1024 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1024
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1024
      21 42 17 38 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1218.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1024
        1218 1024 3 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 38 42
        76 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 38 17 42
        79 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1445 ordered_query1181
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 17 38 21
        79 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2831 ordered_query2567
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 17 21
        76 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2852 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1218_1074 :
    rowColumnCheck integerGrams directData pair1218 1074 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1074
    1074 pair_query1074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1074
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1074
      21 42 18 39 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1218.permutations pair_query1074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1074
        1218 1074 3 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1074
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 39 42
        204 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 18 42
        207 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1446 ordered_query1248
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 18 39 21
        207 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2832 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 18 21
        204 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2853 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
