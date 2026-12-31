/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch008.coefficient_1507_2207
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1507_2207 :
    rowColumnCheck integerGrams directData pair1507 2207 = true := by
  apply row_decoded_column integerGrams directData pair1507 pair2207
    2207 pair_query2207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1507 pair2207
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1507 pair2207
      28 37 55 62 0
      0 0 0 0
      pair_query1507.permutations pair_query2207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1507 pair2207
        1507 2207 103 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1507 pair_query2207
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 55 62 37
        85 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1931 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 62 55 37
        50 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1938 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 62 28
        50 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query4182
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 55 28
        85 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3713
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1508_0603 :
    rowColumnCheck integerGrams directData pair1508 603 = true := by
  apply row_decoded_column integerGrams directData pair1508 pair0603
    603 pair_query0603.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair0603
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1508 pair0603
      28 38 9 45 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1508.permutations pair_query0603.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1508 pair0603
        1508 603 111 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1508 pair_query0603
        holo_map111 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 9 45 38
        42 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1885 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 9 38
        69 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 45 28
        69 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 9 28
        42 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query0631
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1508_1350 :
    rowColumnCheck integerGrams directData pair1508 1350 = true := by
  apply row_decoded_column integerGrams directData pair1508 pair1350
    1350 pair_query1350.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair1350
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1508 pair1350
      28 38 24 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1508.permutations pair_query1350.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1508 pair1350
        1508 1350 111 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1508 pair_query1350
        holo_map111 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 42 38
        76 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 42 24 38
        35 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1918 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 42 28
        35 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query2842
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 24 28
        76 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1508_1508 :
    rowColumnCheck integerGrams directData pair1508 1508 = true := by
  apply row_decoded_column integerGrams directData pair1508 pair1508
    1508 pair_query1508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1508 pair1508
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1508 pair1508
      28 38 28 38 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1508.permutations pair_query1508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1508 pair1508
        1508 1508 111 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1508 pair_query1508
        holo_map111 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 38 38
        0 0 28 38 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 38 28 38
        111 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1914 ordered_query1914
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 28 38 28
        111 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2574 ordered_query2574
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 28 28
        0 0 38 28 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2574 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1509_0660 :
    rowColumnCheck integerGrams directData pair1509 660 = true := by
  apply row_decoded_column integerGrams directData pair1509 pair0660
    660 pair_query0660.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair0660
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1509 pair0660
      28 39 10 45 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1509.permutations pair_query0660.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1509 pair0660
        1509 660 239 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1509 pair_query0660
        holo_map239 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 45 39
        170 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1886 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 10 39
        69 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 45 28
        69 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 10 28
        170 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2658 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1509_1392 :
    rowColumnCheck integerGrams directData pair1509 1392 = true := by
  apply row_decoded_column integerGrams directData pair1509 pair1392
    1392 pair_query1392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair1392
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1509 pair1392
      28 39 25 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1509.permutations pair_query1392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1509 pair1392
        1509 1392 239 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1509 pair_query1392
        holo_map239 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 42 39
        204 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 42 25 39
        35 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1918 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 42 28
        35 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2638 ordered_query2842
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 25 28
        204 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1509_1509 :
    rowColumnCheck integerGrams directData pair1509 1509 = true := by
  apply row_decoded_column integerGrams directData pair1509 pair1509
    1509 pair_query1509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1509 pair1509
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1509 pair1509
      28 39 28 39 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1509.permutations pair_query1509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1509 pair1509
        1509 1509 239 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1509 pair_query1509
        holo_map239 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 39 39
        0 0 28 39 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 39 28 39
        239 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1915 ordered_query1915
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 28 39 28
        239 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2641 ordered_query2641
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 28 28
        0 0 39 28 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2641 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1510_0716 :
    rowColumnCheck integerGrams directData pair1510 716 = true := by
  apply row_decoded_column integerGrams directData pair1510 pair0716
    716 pair_query0716.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair0716
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1510 pair0716
      28 40 11 45 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1510.permutations pair_query0716.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1510 pair0716
        1510 716 231 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1510 pair_query0716
        holo_map231 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 45 40
        162 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1887 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 11 40
        69 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 45 28
        69 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 11 28
        162 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2725 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1510_1433 :
    rowColumnCheck integerGrams directData pair1510 1433 = true := by
  apply row_decoded_column integerGrams directData pair1510 pair1433
    1433 pair_query1433.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair1433
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1510 pair1433
      28 40 26 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1510.permutations pair_query1433.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1510 pair1433
        1510 1433 231 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1510 pair_query1433
        holo_map231 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 42 40
        196 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 42 26 40
        35 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1918 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 42 28
        35 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2706 ordered_query2842
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 26 28
        196 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1510_1510 :
    rowColumnCheck integerGrams directData pair1510 1510 = true := by
  apply row_decoded_column integerGrams directData pair1510 pair1510
    1510 pair_query1510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1510 pair1510
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1510 pair1510
      28 40 28 40 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1510.permutations pair_query1510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1510 pair1510
        1510 1510 231 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1510 pair_query1510
        holo_map231 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 40 40
        0 0 28 40 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 40 28 40
        231 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1916 ordered_query1916
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 28 40 28
        231 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2708 ordered_query2708
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 28 28
        0 0 40 28 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2708 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1511_0771 :
    rowColumnCheck integerGrams directData pair1511 771 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair0771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair0771
      28 41 12 45 0
      0 0 0 0
      pair_query1511.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair0771
        1511 771 99 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 45 41
        38 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 12 41
        69 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 45 28
        69 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 12 28
        38 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1511_1267 :
    rowColumnCheck integerGrams directData pair1511 1267 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1267
    1267 pair_query1267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1267
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1267
      28 41 22 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1511.permutations pair_query1267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1267
        1511 1267 99 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1267
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 46 41
        36 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 46 22 41
        71 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1922 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 46 28
        71 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query3110
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 22 28
        36 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2793 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1511_1308 :
    rowColumnCheck integerGrams directData pair1511 1308 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1308
    1308 pair_query1308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1308
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1308
      28 41 23 43 0
      0 0 0 0
      pair_query1511.permutations pair_query1308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1308
        1511 1308 99 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1308
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 43 41
        68 1 15 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 43 23 41
        39 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1919 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 43 28
        39 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2770 ordered_query2909
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 23 28
        68 1 27 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1085 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1511_1473 :
    rowColumnCheck integerGrams directData pair1511 1473 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1473
    1473 pair_query1473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1473
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1473
      28 41 27 42 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1511.permutations pair_query1473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1473
        1511 1473 99 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1473
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 42 41
        64 1 25 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 42 27 41
        35 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1918 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 42 28
        35 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2774 ordered_query2842
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 27 28
        64 1 37 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1515 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1511_1511 :
    rowColumnCheck integerGrams directData pair1511 1511 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1511
    1511 pair_query1511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1511
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1511
      28 41 28 41 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1511.permutations pair_query1511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1511
        1511 1511 99 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1511
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 41 41
        0 0 28 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 41 28 41
        99 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1917 ordered_query1917
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 28 41 28
        99 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2775 ordered_query2775
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 28 28
        0 0 41 28 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2775 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1511_1545 :
    rowColumnCheck integerGrams directData pair1511 1545 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1545
    1545 pair_query1545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1545
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1545
      28 41 29 37 0
      0 0 0 0
      pair_query1511.permutations pair_query1545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1545
        1511 1545 99 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1545
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 37 41
        4 1 25 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 37 29 41
        103 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1913 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 37 28
        103 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2776 ordered_query2507
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 29 28
        4 1 17 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0715 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1511_1790 :
    rowColumnCheck integerGrams directData pair1511 1790 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair1790
    1790 pair_query1790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair1790
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair1790
      28 41 36 44 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1511.permutations pair_query1790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair1790
        1511 1790 99 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query1790
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 44 41
        6 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1912 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 44 36 41
        101 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1920 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 44 28
        101 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2783 ordered_query2976
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 36 28
        6 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2791 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1511_2185 :
    rowColumnCheck integerGrams directData pair1511 2185 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair2185
    2185 pair_query2185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair2185
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair2185
      28 41 53 65 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1511.permutations pair_query2185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair2185
        1511 2185 99 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query2185
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 53 65 41
        55 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1929 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 65 53 41
        84 2 6 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1941 ordered_query3592
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 53 65 28
        84 2 26 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2800 ordered_query4383
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 53 28
        55 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2812 ordered_query3579
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1511_2208 :
    rowColumnCheck integerGrams directData pair1511 2208 = true := by
  apply row_decoded_column integerGrams directData pair1511 pair2208
    2208 pair_query2208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1511 pair2208
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1511 pair2208
      28 41 55 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1511.permutations pair_query2208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1511 pair2208
        1511 2208 99 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1511 pair_query2208
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 55 63 41
        85 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1931 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 63 55 41
        54 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1939 ordered_query3726
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 55 63 28
        54 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2802 ordered_query4249
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 55 28
        85 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2810 ordered_query3713
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
