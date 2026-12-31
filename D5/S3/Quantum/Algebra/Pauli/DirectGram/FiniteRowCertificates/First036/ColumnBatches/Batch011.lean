/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch011.coefficient_1804_0846
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Pairs036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Pairs036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1804_0846 :
    rowColumnCheck integerGrams directData pair1804 846 = true := by
  apply row_decoded_column integerGrams directData pair1804 pair0846
    846 pair_query0846.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1804 pair0846
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1804 pair0846
      36 58 13 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1804.permutations pair_query0846.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1804 pair0846
        1804 846 120 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1804 pair_query0846
        holo_map120 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 66 58
        40 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2425 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 13 58
        80 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 66 36
        80 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 13 36
        40 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1804_1644 :
    rowColumnCheck integerGrams directData pair1804 1644 = true := by
  apply row_decoded_column integerGrams directData pair1804 pair1644
    1644 pair_query1644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1804 pair1644
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1804 pair1644
      36 58 31 63 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1804.permutations pair_query1644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1804 pair1644
        1804 1644 120 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1804 pair_query1644
        holo_map120 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 63 58
        72 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2443 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 31 58
        48 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 63 36
        48 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 31 36
        72 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1804_1804 :
    rowColumnCheck integerGrams directData pair1804 1804 = true := by
  apply row_decoded_column integerGrams directData pair1804 pair1804
    1804 pair_query1804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1804 pair1804
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1804 pair1804
      36 58 36 58 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1804.permutations pair_query1804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1804 pair1804
        1804 1804 120 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1804 pair_query1804
        holo_map120 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 58 58
        0 0 36 58 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 58 36 58
        120 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2470 ordered_query2470
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 36 58 36
        120 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3922 ordered_query3922
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 36 36
        0 0 58 36 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3922 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1805_0899 :
    rowColumnCheck integerGrams directData pair1805 899 = true := by
  apply row_decoded_column integerGrams directData pair1805 pair0899
    899 pair_query0899.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1805 pair0899
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1805 pair0899
      36 59 14 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1805.permutations pair_query0899.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1805 pair0899
        1805 899 248 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1805 pair_query0899
        holo_map248 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 66 59
        168 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 14 59
        80 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 66 36
        80 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 14 36
        168 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1805_1679 :
    rowColumnCheck integerGrams directData pair1805 1679 = true := by
  apply row_decoded_column integerGrams directData pair1805 pair1679
    1679 pair_query1679.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1805 pair1679
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1805 pair1679
      36 59 32 63 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1805.permutations pair_query1679.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1805 pair1679
        1805 1679 248 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1805 pair_query1679
        holo_map248 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 63 59
        200 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2444 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 32 59
        48 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 63 36
        48 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 32 36
        200 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1805_1805 :
    rowColumnCheck integerGrams directData pair1805 1805 = true := by
  apply row_decoded_column integerGrams directData pair1805 pair1805
    1805 pair_query1805.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1805 pair1805
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1805 pair1805
      36 59 36 59 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1805.permutations pair_query1805.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1805 pair1805
        1805 1805 248 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1805 pair_query1805
        holo_map248 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 59 59
        0 0 36 59 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 59 36 59
        248 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2471 ordered_query2471
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 36 59 36
        248 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3989 ordered_query3989
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 36 36
        0 0 59 36 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3989 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1806_0951 :
    rowColumnCheck integerGrams directData pair1806 951 = true := by
  apply row_decoded_column integerGrams directData pair1806 pair0951
    951 pair_query0951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1806 pair0951
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1806 pair0951
      36 60 15 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1806.permutations pair_query0951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1806 pair0951
        1806 951 240 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1806 pair_query0951
        holo_map240 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 66 60
        160 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 15 60
        80 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 66 36
        80 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 15 36
        160 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1806_1713 :
    rowColumnCheck integerGrams directData pair1806 1713 = true := by
  apply row_decoded_column integerGrams directData pair1806 pair1713
    1713 pair_query1713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1806 pair1713
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1806 pair1713
      36 60 33 63 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1806.permutations pair_query1713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1806 pair1713
        1806 1713 240 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1806 pair_query1713
        holo_map240 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 63 60
        192 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 33 60
        48 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 63 36
        48 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 33 36
        192 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1806_1806 :
    rowColumnCheck integerGrams directData pair1806 1806 = true := by
  apply row_decoded_column integerGrams directData pair1806 pair1806
    1806 pair_query1806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1806 pair1806
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1806 pair1806
      36 60 36 60 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1806.permutations pair_query1806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1806 pair1806
        1806 1806 240 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1806 pair_query1806
        holo_map240 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 60 60
        0 0 36 60 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 60 36 60
        240 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2472 ordered_query2472
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 36 60 36
        240 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4056 ordered_query4056
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 36 36
        0 0 60 36 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4056 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1807_0566 :
    rowColumnCheck integerGrams directData pair1807 566 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair0566
    566 pair_query0566.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair0566
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair0566
      36 61 8 66 0
      0 0 0 0
      pair_query1807.permutations pair_query0566.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair0566
        1807 566 116 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query0566
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 66 61
        36 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 8 61
        80 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 66 36
        80 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 8 36
        36 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1807_1241 :
    rowColumnCheck integerGrams directData pair1807 1241 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1241
    1241 pair_query1241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1241
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1241
      36 61 21 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1807.permutations pair_query1241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1241
        1807 1241 116 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1241
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 65 61
        38 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 65 21 61
        82 3 6 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2477 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 65 36
        82 3 10 12 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query4391
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 21 36
        38 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1807_1534 :
    rowColumnCheck integerGrams directData pair1807 1534 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1534
    1534 pair_query1534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1534
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1534
      36 61 28 64 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1807.permutations pair_query1534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1534
        1807 1534 116 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1534
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 64 61
        6 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2440 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 64 28 61
        114 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2476 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 64 36
        114 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4115 ordered_query4324
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 28 36
        6 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1807_1607 :
    rowColumnCheck integerGrams directData pair1807 1607 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1607
    1607 pair_query1607.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1607
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1607
      36 61 30 62 0
      0 0 0 0
      pair_query1807.permutations pair_query1607.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1607
        1807 1607 116 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1607
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 62 61
        64 1 16 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 62 30 61
        52 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2474 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 62 36
        52 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query4190
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 30 36
        64 1 39 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1807_1746 :
    rowColumnCheck integerGrams directData pair1807 1746 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1746
    1746 pair_query1746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1746
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1746
      36 61 34 63 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1807.permutations pair_query1746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1746
        1807 1746 116 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1746
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 63 61
        68 1 36 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 34 61
        48 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 63 36
        48 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 34 36
        68 1 29 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1186 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1807_1772 :
    rowColumnCheck integerGrams directData pair1807 1772 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1772
    1772 pair_query1772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1772
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1772
      36 61 35 57 0
      0 0 0 0
      pair_query1807.permutations pair_query1772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1772
        1807 1772 116 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1772
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 57 61
        4 1 36 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 57 35 61
        112 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2469 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 57 36
        112 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query3855
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 35 36
        4 1 19 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0786 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1807_1807 :
    rowColumnCheck integerGrams directData pair1807 1807 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1807
    1807 pair_query1807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1807
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1807
      36 61 36 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1807.permutations pair_query1807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1807
        1807 1807 116 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1807
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 61 61
        0 0 36 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 61 36 61
        116 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2473 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 61 36
        116 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query4123
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 36 36
        0 0 61 36 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4123 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1807_1967 :
    rowColumnCheck integerGrams directData pair1807 1967 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair1967
    1967 pair_query1967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair1967
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair1967
      36 61 42 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1807.permutations pair_query1967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair1967
        1807 1967 116 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query1967
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 42 56 61
        37 3 4 15 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2454 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 56 42 61
        81 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2468 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 56 36
        81 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query3788
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 42 36
        37 3 16 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4143 ordered_query2850
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1807_2053 :
    rowColumnCheck integerGrams directData pair1807 2053 = true := by
  apply row_decoded_column integerGrams directData pair1807 pair2053
    2053 pair_query2053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1807 pair2053
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1807 pair2053
      36 61 46 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1807.permutations pair_query2053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1807 pair2053
        1807 2053 116 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1807 pair_query2053
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 46 52 61
        65 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2458 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 52 46 61
        53 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2464 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 52 36
        53 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query3520
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 46 36
        65 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3118
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1808_0324 :
    rowColumnCheck integerGrams directData pair1808 324 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair0324
    324 pair_query0324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair0324
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair0324
      36 62 4 66 0
      0 0 0 0
      pair_query1808.permutations pair_query0324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair0324
        1808 324 52 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query0324
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 66 62
        100 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 4 62
        80 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 66 36
        80 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 4 36
        100 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1808_1195 :
    rowColumnCheck integerGrams directData pair1808 1195 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1195
    1195 pair_query1195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1195
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1195
      36 62 20 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1808.permutations pair_query1195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1195
        1808 1195 52 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1195
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 65 62
        102 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2432 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 65 20 62
        82 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2477 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 65 36
        82 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4174 ordered_query4391
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 20 36
        102 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4219 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
