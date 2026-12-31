/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch016.coefficient_1567_1567
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1567_1567 :
    rowColumnCheck integerGrams directData pair1567 1567 = true := by
  apply row_decoded_column integerGrams directData pair1567 pair1567
    1567 pair_query1567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1567 pair1567
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1567 pair1567
      29 59 29 59 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1567.permutations pair_query1567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1567 pair1567
        1567 1567 250 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1567 pair_query1567
        holo_map250 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 59 59
        0 0 29 59 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 59 29 59
        250 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2002 ordered_query2002
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 29 59 29
        250 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3982 ordered_query3982
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 29 29
        0 0 59 29 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3982 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1568_0950 :
    rowColumnCheck integerGrams directData pair1568 950 = true := by
  apply row_decoded_column integerGrams directData pair1568 pair0950
    950 pair_query0950.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1568 pair0950
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1568 pair0950
      29 60 15 65 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1568.permutations pair_query0950.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1568 pair0950
        1568 950 242 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1568 pair_query0950
        holo_map242 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 15 65 60
        162 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1958 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 15 60
        80 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2008 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 65 29
        80 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 15 29
        162 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query1034
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1568_1454 :
    rowColumnCheck integerGrams directData pair1568 1454 = true := by
  apply row_decoded_column integerGrams directData pair1568 pair1454
    1454 pair_query1454.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1568 pair1454
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1568 pair1454
      29 60 26 63 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1568.permutations pair_query1454.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1568 pair1454
        1568 1454 242 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1568 pair_query1454
        holo_map242 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 63 60
        192 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 26 60
        50 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2006 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 63 29
        50 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 26 29
        192 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1568_1568 :
    rowColumnCheck integerGrams directData pair1568 1568 = true := by
  apply row_decoded_column integerGrams directData pair1568 pair1568
    1568 pair_query1568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1568 pair1568
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1568 pair1568
      29 60 29 60 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1568.permutations pair_query1568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1568 pair1568
        1568 1568 242 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1568 pair_query1568
        holo_map242 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 60 60
        0 0 29 60 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 60 29 60
        242 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2003 ordered_query2003
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 29 60 29
        242 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4049 ordered_query4049
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 29 29
        0 0 60 29 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4049 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1569_0565 :
    rowColumnCheck integerGrams directData pair1569 565 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair0565
    565 pair_query0565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair0565
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair0565
      29 61 8 65 0
      0 0 0 0
      pair_query1569.permutations pair_query0565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair0565
        1569 565 118 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query0565
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 65 61
        38 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 8 61
        80 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2008 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 65 29
        80 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 8 29
        38 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1569_1242 :
    rowColumnCheck integerGrams directData pair1569 1242 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1242
    1242 pair_query1242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1242
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1242
      29 61 21 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1569.permutations pair_query1242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1242
        1569 1242 118 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1242
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 66 61
        36 2 23 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 21 61
        82 3 5 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2009 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 66 29
        82 3 10 13 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4108 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 21 29
        36 2 7 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4153 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1569_1327 :
    rowColumnCheck integerGrams directData pair1569 1327 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1327
    1327 pair_query1327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1327
      29 61 23 62 0
      0 0 0 0
      pair_query1569.permutations pair_query1327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1327
        1569 1327 118 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1327
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 62 61
        64 1 15 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 62 23 61
        54 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2005 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 62 29
        54 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query4183
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 23 29
        64 1 39 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1565 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1569_1494 :
    rowColumnCheck integerGrams directData pair1569 1494 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1494
    1494 pair_query1494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1494
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1494
      29 61 27 63 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1569.permutations pair_query1494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1494
        1569 1494 118 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1494
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 63 61
        68 1 35 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 27 61
        50 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2006 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 63 29
        50 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 27 29
        68 1 29 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1185 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1569_1527 :
    rowColumnCheck integerGrams directData pair1569 1527 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1527
    1527 pair_query1527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1527
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1527
      29 61 28 57 0
      0 0 0 0
      pair_query1569.permutations pair_query1527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1527
        1569 1527 118 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1527
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 57 61
        4 1 35 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 57 28 61
        114 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2000 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 57 29
        114 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query3848
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 28 29
        4 1 19 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0785 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1569_1569 :
    rowColumnCheck integerGrams directData pair1569 1569 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1569
    1569 pair_query1569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1569
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1569
      29 61 29 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1569.permutations pair_query1569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1569
        1569 1569 118 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1569
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 61 61
        0 0 29 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 29 61
        118 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2004 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 61 29
        118 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 29 29
        0 0 61 29 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4116 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1569_1779 :
    rowColumnCheck integerGrams directData pair1569 1779 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1779
    1779 pair_query1779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1779
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1779
      29 61 35 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1569.permutations pair_query1779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1779
        1569 1779 118 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1779
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 64 61
        6 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 64 35 61
        112 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2007 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 64 29
        112 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query4317
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 35 29
        6 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1569_1966 :
    rowColumnCheck integerGrams directData pair1569 1966 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair1966
    1966 pair_query1966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair1966
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair1966
      29 61 42 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1569.permutations pair_query1966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair1966
        1569 1966 118 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query1966
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 42 55 61
        39 3 4 15 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1985 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 42 61
        81 2 6 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1998 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 55 29
        81 2 27 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 42 29
        39 3 16 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4142 ordered_query2843
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1569_2032 :
    rowColumnCheck integerGrams directData pair1569 2032 = true := by
  apply row_decoded_column integerGrams directData pair1569 pair2032
    2032 pair_query2032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1569 pair2032
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1569 pair2032
      29 61 45 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1569.permutations pair_query2032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1569 pair2032
        1569 2032 118 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1569 pair_query2032
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 52 61
        65 2 6 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1988 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 45 61
        55 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 52 29
        55 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 45 29
        65 2 27 15 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1570_0323 :
    rowColumnCheck integerGrams directData pair1570 323 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair0323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair0323
      29 62 4 65 0
      0 0 0 0
      pair_query1570.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair0323
        1570 323 54 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 65 62
        102 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 4 62
        80 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2008 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 65 29
        80 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 4 29
        102 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1570_1196 :
    rowColumnCheck integerGrams directData pair1570 1196 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair1196
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair1196
      29 62 20 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1570.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair1196
        1570 1196 54 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 66 62
        100 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 20 62
        82 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2009 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 66 29
        82 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 20 29
        100 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1570_1326 :
    rowColumnCheck integerGrams directData pair1570 1326 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair1326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair1326
      29 62 23 61 0
      0 0 0 0
      pair_query1570.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair1326
        1570 1326 54 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 61 62
        64 1 15 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 23 62
        118 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2004 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 61 29
        118 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 23 29
        64 1 29 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1570_1488 :
    rowColumnCheck integerGrams directData pair1570 1488 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair1488
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair1488
      29 62 27 57 0
      0 0 0 0
      pair_query1570.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair1488
        1570 1488 54 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 57 62
        68 1 35 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 57 27 62
        114 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2000 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 57 29
        114 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query3848
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 27 29
        68 1 19 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0785 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1570_1533 :
    rowColumnCheck integerGrams directData pair1570 1533 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair1533
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair1533
      29 62 28 63 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1570.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair1533
        1570 1533 54 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 63 62
        4 1 35 39 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 28 62
        50 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2006 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 63 29
        50 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 28 29
        4 1 29 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1185 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1570_1570 :
    rowColumnCheck integerGrams directData pair1570 1570 = true := by
  apply row_decoded_column integerGrams directData pair1570 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1570 pair1570
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1570 pair1570
      29 62 29 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1570.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1570 pair1570
        1570 1570 54 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1570 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 62 62
        0 0 29 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 62 29 62
        54 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2005 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 62 29
        54 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query4183
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 29 29
        0 0 62 29 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4183 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
