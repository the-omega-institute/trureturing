/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch023
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch023.coefficient_0888_1557
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Pairs036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0888_1557 :
    rowColumnCheck integerGrams directData pair0888 1557 = true := by
  apply row_decoded_column integerGrams directData pair0888 pair1557
    1557 pair_query1557.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0888 pair1557
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0888 pair1557
      14 55 29 49 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0888.permutations pair_query1557.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0888 pair1557
        888 1557 251 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0888 pair_query1557
        holo_map251 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 49 55
        170 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0967 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 29 55
        81 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 49 14
        81 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 29 14
        170 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0889_0889 :
    rowColumnCheck integerGrams directData pair0889 889 = true := by
  apply row_decoded_column integerGrams directData pair0889 pair0889
    889 pair_query0889.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0889 pair0889
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0889 pair0889
      14 56 14 56 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0889.permutations pair_query0889.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0889 pair0889
        889 889 249 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0889 pair_query0889
        holo_map249 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 56 56
        0 0 14 56 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0994 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 56 14 56
        249 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0994 ordered_query0994
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 14 56 14
        249 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3766 ordered_query3766
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 14 14
        0 0 56 14 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3766 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0889_1669 :
    rowColumnCheck integerGrams directData pair0889 1669 = true := by
  apply row_decoded_column integerGrams directData pair0889 pair1669
    1669 pair_query1669.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0889 pair1669
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0889 pair1669
      14 56 32 53 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0889.permutations pair_query1669.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0889 pair1669
        889 1669 249 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0889 pair_query1669
        holo_map249 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 53 56
        96 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 53 32 56
        153 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0991 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 53 14
        153 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3565
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 32 14
        96 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0889_1795 :
    rowColumnCheck integerGrams directData pair0889 1795 = true := by
  apply row_decoded_column integerGrams directData pair0889 pair1795
    1795 pair_query1795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0889 pair1795
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0889 pair1795
      14 56 36 49 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0889.permutations pair_query1795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0889 pair1795
        889 1795 249 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0889 pair_query1795
        holo_map249 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 49 56
        168 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0974 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 36 56
        81 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 49 14
        81 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 36 14
        168 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0890_0194 :
    rowColumnCheck integerGrams directData pair0890 194 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0194
    194 pair_query0194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0194
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0194
      14 57 2 63 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0890.permutations pair_query0194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0194
        890 194 216 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0194
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 63 57
        64 1 12 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0940 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 63 2 57
        152 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1001 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 63 14
        152 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query4235
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 2 14
        64 1 9 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0362 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0890_0443 :
    rowColumnCheck integerGrams directData pair0890 443 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0443
    443 pair_query0443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0443
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0443
      14 57 6 62 0
      0 0 0 0
      pair_query0890.permutations pair_query0443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0443
        890 443 216 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0443
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 62 57
        68 1 32 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 6 57
        156 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1000 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 62 14
        156 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 6 14
        68 1 9 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0890_0676 :
    rowColumnCheck integerGrams directData pair0890 676 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0676
    676 pair_query0676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0676
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0676
      14 57 10 61 0
      0 0 0 0
      pair_query0890.permutations pair_query0676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0676
        890 676 216 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0676
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 61 57
        4 1 32 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 10 57
        220 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0999 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 61 14
        220 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 10 14
        4 1 9 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0890_0785 :
    rowColumnCheck integerGrams directData pair0890 785 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0785
    785 pair_query0785.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0785
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0785
      14 57 12 59 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0890.permutations pair_query0785.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0785
        890 785 216 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0785
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 59 57
        136 1 13 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0950 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 59 12 57
        80 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0997 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 59 14
        80 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query3967
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 12 14
        136 1 9 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0363 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0890_0840 :
    rowColumnCheck integerGrams directData pair0890 840 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0840
    840 pair_query0840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0840
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0840
      14 57 13 60 0
      0 0 0 0
      pair_query0890.permutations pair_query0840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0840
        890 840 216 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0840
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 60 57
        128 1 23 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 60 13 57
        88 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0998 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 60 14
        88 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query4034
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 13 14
        128 1 9 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0393 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0890_0890 :
    rowColumnCheck integerGrams directData pair0890 890 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0890
    890 pair_query0890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0890
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0890
      14 57 14 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0890.permutations pair_query0890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0890
        890 890 216 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0890
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 57 57
        0 0 14 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 57 14 57
        216 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0995 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 57 14
        216 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query3833
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 14 14
        0 0 57 14 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3833 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0890_0943 :
    rowColumnCheck integerGrams directData pair0890 943 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair0943
    943 pair_query0943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair0943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair0943
      14 57 15 58 0
      0 0 0 0
      pair_query0890.permutations pair_query0943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair0943
        890 943 216 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query0943
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 58 57
        8 1 23 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 58 15 57
        208 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0996 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 58 14
        208 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query3900
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 15 14
        8 1 9 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0393 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0890_1886 :
    rowColumnCheck integerGrams directData pair0890 1886 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair1886
    1886 pair_query1886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair1886
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair1886
      14 57 39 53 0
      0 0 0 0
      pair_query0890.permutations pair_query1886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair1886
        890 1886 216 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query1886
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 39 53 57
        65 2 3 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0977 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 53 39 57
        153 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0991 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 53 14
        153 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3565
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 39 14
        65 2 24 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query2627
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0890_1984 :
    rowColumnCheck integerGrams directData pair0890 1984 = true := by
  apply row_decoded_column integerGrams directData pair0890 pair1984
    1984 pair_query1984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0890 pair1984
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0890 pair1984
      14 57 43 49 0
      0 0 0 0
      pair_query0890.permutations pair_query1984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0890 pair1984
        890 1984 216 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0890 pair_query1984
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 43 49 57
        137 2 4 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0981 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 43 57
        81 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 49 14
        81 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 43 14
        137 2 24 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query2895
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0891_0258 :
    rowColumnCheck integerGrams directData pair0891 258 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0258
    258 pair_query0258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0258
      14 58 3 63 0
      0 0 0 0
      pair_query0891.permutations pair_query0258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0258
        891 258 208 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0258
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 63 58
        72 2 18 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 63 3 58
        152 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1001 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 63 14
        152 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query4235
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 3 14
        72 2 7 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0891_0503 :
    rowColumnCheck integerGrams directData pair0891 503 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0503
    503 pair_query0503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0503
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0503
      14 58 7 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0891.permutations pair_query0503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0503
        891 503 208 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0503
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 62 58
        76 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 7 58
        156 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1000 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 62 14
        156 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3893 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 7 14
        76 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3948 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0891_0732 :
    rowColumnCheck integerGrams directData pair0891 732 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0732
    732 pair_query0732.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0732
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0732
      14 58 11 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0891.permutations pair_query0732.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0732
        891 732 208 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0732
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 61 58
        12 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 11 58
        220 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0999 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 61 14
        220 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 11 14
        12 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0891_0786 :
    rowColumnCheck integerGrams directData pair0891 786 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0786
    786 pair_query0786.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0786
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0786
      14 58 12 60 0
      0 0 0 0
      pair_query0891.permutations pair_query0786.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0786
        891 786 208 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0786
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 60 58
        136 1 13 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 60 12 58
        88 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0998 ordered_query0862
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 12 60 14
        88 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3898 ordered_query4034
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 12 14
        136 1 29 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0891_0839 :
    rowColumnCheck integerGrams directData pair0891 839 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0839
    839 pair_query0839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0839
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0839
      14 58 13 59 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0891.permutations pair_query0839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0839
        891 839 208 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0839
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 59 58
        128 1 23 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 59 13 58
        80 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0997 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 59 14
        80 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query3967
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 13 14
        128 1 39 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1593 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0891_0891 :
    rowColumnCheck integerGrams directData pair0891 891 = true := by
  apply row_decoded_column integerGrams directData pair0891 pair0891
    891 pair_query0891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0891 pair0891
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0891 pair0891
      14 58 14 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0891.permutations pair_query0891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0891 pair0891
        891 891 208 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0891 pair_query0891
        holo_map208 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 58 58
        0 0 14 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 58 14 58
        208 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0996 ordered_query0996
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 14 58 14
        208 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3900 ordered_query3900
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 14 14
        0 0 58 14 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3900 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
