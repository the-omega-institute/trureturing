/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch005.coefficient_1644_1804
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1644_1804 :
    rowColumnCheck integerGrams directData pair1644 1804 = true :=
  row_decoded_column integerGrams directData pair1644 pair1804 1804 pair_query1804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1644 pair1804 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1644
    pair1804 31 63 36 58 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1644.permutations pair_query1804.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1644 pair1804 1644 1804 120 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1644 pair_query1804 holo_map120
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 58 63 72 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2113 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58 36 63 48 2 2 7 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 58 31 48 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4257
    ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 36 31 72 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4279 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1645_0131 :
    rowColumnCheck integerGrams directData pair1645 131 = true :=
  row_decoded_column integerGrams directData pair1645 pair0131 131 pair_query0131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair0131 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645 pair0131 31 64 1 65 0 0 0 0 0 pair_query1645.permutations pair_query0131.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1645 pair0131 1645 131 58 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1645 pair_query0131 holo_map058 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1
    65 64 32 1 11 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 65 1 64 26 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2142 ordered_query0131 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 1 65 31 26 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4289 ordered_query4386
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 1 31 32 1 39 1 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1561 (by decide +kernel) )) scalar065_10)

theorem coefficient_1645_1052 :
    rowColumnCheck integerGrams directData pair1645 1052 = true :=
  row_decoded_column integerGrams directData pair1645 pair1052 1052 pair_query1052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1052 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645
    pair1052 31 64 17 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1645.permutations pair_query1052.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1645 pair1052 1645 1052 58 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1052
    holo_map058 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 66 64 34 1 31 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2094 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 66 17 64 24 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2143 ordered_query1203 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 66 31 24 2 14 16 28 1 1 9364787608797905409387662400
    9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4305 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 66 17 31 34 1 29 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4354 ordered_query1170
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1181 (by decide +kernel) )) scalar036_01)

theorem coefficient_1645_1323 :
    rowColumnCheck integerGrams directData pair1645 1323 = true :=
  row_decoded_column integerGrams directData pair1645 pair1323 1323 pair_query1323.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1323 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645 pair1323 31 64 23 58 0 0 0 0 0 pair_query1645.permutations pair_query1323.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1645 pair1323 1645 1323 58 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1323 holo_map058 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    23 58 64 10 2 25 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 58 23 64 48 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2135 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 58 31 48 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query3917
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 23 31 10 2 16 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4346 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1645_1365 :
    rowColumnCheck integerGrams directData pair1645 1365 = true :=
  row_decoded_column integerGrams directData pair1645 pair1365 1365 pair_query1365.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1365 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645 pair1365 31 64 24 57 0 0 0 0 0 pair_query1645.permutations pair_query1365.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1645 pair1365 1645 1365 58 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1365 holo_map058 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    24 57 64 2 1 31 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 24 64 56 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 57 31 56 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4312 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 24 31 2 1 19 21 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_1645_1410 :
    rowColumnCheck integerGrams directData pair1645 1410 = true :=
  row_decoded_column integerGrams directData pair1645 pair1410 1410 pair_query1410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1410 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645
    pair1410 31 64 25 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1645.permutations pair_query1410.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1645 pair1410 1645 1410 58 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1410 holo_map058
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 60 64 130 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2102 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60 25 64 184 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2137 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 60 31 184 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4313
    ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 25 31 130 2 16 22
    28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4348 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1645_1450 :
    rowColumnCheck integerGrams directData pair1645 1450 = true :=
  row_decoded_column integerGrams directData pair1645 pair1450 1450 pair_query1450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1450 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1645 pair1450 31 64 26 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1645.permutations
    pair_query1450.permutations (row_hnum_of_cached_queries integerGrams directData pair1645 pair1450 1645 1450 58 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1645
    pair_query1450 holo_map058 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 59 64 138 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    59 26 64 176 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2136 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 59 31 176 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4314 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 59 26 31 138 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4347 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) )) scalar056_02)

theorem coefficient_1645_1645 :
    rowColumnCheck integerGrams directData pair1645 1645 = true :=
  row_decoded_column integerGrams directData pair1645 pair1645 1645 pair_query1645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1645 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645
    pair1645 31 64 31 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1645.permutations pair_query1645.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1645 pair1645 1645 1645 58 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1645 holo_map058
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 64 64 0 0 31 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 64
    31 64 58 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2141 ordered_query2141 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 31 64 31 58 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4319 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 31 31 0 0 64 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4319 (by decide +kernel) )) scalar056_13)

theorem coefficient_1645_1860 :
    rowColumnCheck integerGrams directData pair1645 1860 = true :=
  row_decoded_column integerGrams directData pair1645 pair1860 1860 pair_query1860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair1860 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1645
    pair1860 31 64 38 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1645.permutations pair_query1860.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1645 pair1860 1645 1860 58 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1645 pair_query1860
    holo_map058 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 55 64 33 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2115 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 55 38 64 27 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2132 ordered_query2610 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 38 55 31 27 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4326 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    55 38 31 33 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4343 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) )) scalar056_06)

theorem coefficient_1645_2028 :
    rowColumnCheck integerGrams directData pair1645 2028 = true :=
  row_decoded_column integerGrams directData pair1645 pair2028 2028 pair_query2028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1645 pair2028 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1645 pair2028 31 64 45 48 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1645.permutations
    pair_query2028.permutations (row_hnum_of_cached_queries integerGrams directData pair1645 pair2028 1645 2028 58 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1645
    pair_query2028 holo_map058 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 45 48 64 11 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2122 ordered_query3280 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    48 45 64 49 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2125 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 48 31 49 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4333 ordered_query3247 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 48 45 31 11 3 17 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4336 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_01)

theorem coefficient_1646_0130 :
    rowColumnCheck integerGrams directData pair1646 130 = true :=
  row_decoded_column integerGrams directData pair1646 pair0130 130 pair_query0130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair0130 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646 pair0130 31 65 1 64 0 0 0 0 0 pair_query1646.permutations pair_query0130.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1646 pair0130 1646 130 26 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1646 pair_query0130 holo_map026 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 64
    65 32 1 11 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 64 1 65 58 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2141 ordered_query0132 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 1 64 31 58 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4356 ordered_query4319
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 1 31 32 1 29 1 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1161 (by decide +kernel) )) scalar065_10)

theorem coefficient_1646_0994 :
    rowColumnCheck integerGrams directData pair1646 994 = true :=
  row_decoded_column integerGrams directData pair1646 pair0994 994 pair_query0994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair0994 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646 pair0994 31 65 16 58 0 0 0 0 0 pair_query1646.permutations pair_query0994.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1646 pair0994 1646 994 26 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1646 pair_query0994 holo_map026 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16
    58 65 42 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 58 16 65 48 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2135 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 58 31 48 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query3917
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 16 31 42 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4413 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_1646_1043 :
    rowColumnCheck integerGrams directData pair1646 1043 = true :=
  row_decoded_column integerGrams directData pair1646 pair1043 1043 pair_query1043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1043 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646 pair1043 31 65 17 57 0 0 0 0 0 pair_query1646.permutations pair_query1043.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1646 pair1043 1646 1043 26 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1646 pair_query1043 holo_map026 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17
    57 65 34 1 31 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 17 65 56 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 57 31 56 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4372 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 17 31 34 1 19 21 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4412 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_1646_1095 :
    rowColumnCheck integerGrams directData pair1646 1095 = true :=
  row_decoded_column integerGrams directData pair1646 pair1095 1095 pair_query1095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1095 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1646 pair1095 31 65 18 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1646.permutations
    pair_query1095.permutations (row_hnum_of_cached_queries integerGrams directData pair1646 pair1095 1646 1095 26 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1646
    pair_query1095 holo_map026 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 60 65 162 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2095 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    60 18 65 184 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2137 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 60 31 184 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4373 ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 60 18 31 162 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4415 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )) scalar056_02)

theorem coefficient_1646_1142 :
    rowColumnCheck integerGrams directData pair1646 1142 = true :=
  row_decoded_column integerGrams directData pair1646 pair1142 1142 pair_query1142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1142 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646
    pair1142 31 65 19 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1646.permutations pair_query1142.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1646 pair1142 1646 1142 26 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1646 pair_query1142 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 59 65 170 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2096 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 59 19 65 176 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2136 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 59 31 176 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4374
    ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 19 31 170 2 16 23
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4414 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1646_1374 :
    rowColumnCheck integerGrams directData pair1646 1374 = true :=
  row_decoded_column integerGrams directData pair1646 pair1374 1374 pair_query1374.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1374 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646
    pair1374 31 65 24 66 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1646.permutations pair_query1374.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1646 pair1374 1646 1374 26 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1646 pair_query1374 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 66 65 2 1 31 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2101 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    24 65 24 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2143 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 66 31 24 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4379 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 66 24 31 2 1 29 21 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4421 ordered_query1639 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1181 (by decide +kernel) )) scalar036_01)

theorem coefficient_1646_1646 :
    rowColumnCheck integerGrams directData pair1646 1646 = true :=
  row_decoded_column integerGrams directData pair1646 pair1646 1646 pair_query1646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1646 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646
    pair1646 31 65 31 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1646.permutations pair_query1646.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1646 pair1646 1646 1646 26 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1646 pair_query1646 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 65 65 0 0 31 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 65
    31 65 26 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2142 ordered_query2142 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 31 65 31 26 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4386 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 31 31 0 0 65 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4386 (by decide +kernel) )) scalar056_13)

theorem coefficient_1646_1859 :
    rowColumnCheck integerGrams directData pair1646 1859 = true :=
  row_decoded_column integerGrams directData pair1646 pair1859 1859 pair_query1859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair1859 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1646 pair1859 31 65 38 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1646.permutations
    pair_query1859.permutations (row_hnum_of_cached_queries integerGrams directData pair1646 pair1859 1646 1859 26 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1646
    pair_query1859 holo_map026 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 54 65 33 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2115 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 54 38 65 59 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2131 ordered_query2611 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 38 54 31 59 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4393 ordered_query3649 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65
    54 38 31 33 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) )) scalar056_02)

theorem coefficient_1646_2006 :
    rowColumnCheck integerGrams directData pair1646 2006 = true :=
  row_decoded_column integerGrams directData pair1646 pair2006 2006 pair_query2006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1646 pair2006 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1646
    pair2006 31 65 44 48 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1646.permutations pair_query2006.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1646 pair2006 1646 2006 26 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1646 pair_query2006 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 44 48 65 43 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2121 ordered_query3281 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 48 44 65 49 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2125 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 48 31 49 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399
    ordered_query3247 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 48 44 31 43 3 17 12
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4403 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1647_0058 :
    rowColumnCheck integerGrams directData pair1647 58 = true :=
  row_decoded_column integerGrams directData pair1647 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0058 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1647 pair0058 31 66 0 58 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1647.permutations
    pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair0058 1647 58 24 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 58 66 40 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 58 0 66 48 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2135 ordered_query0066 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 58 31 48 2 17 11 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query4422 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 58 0 31 40 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4480 ordered_query0031
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1647_0123 :
    rowColumnCheck integerGrams directData pair1647 123 = true :=
  row_decoded_column integerGrams directData pair1647 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0123 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1647 pair0123 31 66 1 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1647.permutations
    pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair0123 1647 123 24 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 57 66 32 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2078 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 57 1 66 56 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2134 ordered_query0133 First066Data.first066_mixed_map056
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 57 31 56 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4423 ordered_query3850 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 57 1 31 32 1 19 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4479 ordered_query0098 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761 (by decide +kernel) )) scalar063_03)

theorem coefficient_1647_0191 :
    rowColumnCheck integerGrams directData pair1647 191 = true :=
  row_decoded_column integerGrams directData pair1647 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647 pair0191 31 66 2 60 0 0 0 0 0 pair_query1647.permutations pair_query0191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1647 pair0191 1647 191 24 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query0191 holo_map024 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2
    60 66 160 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 60 2 66 184 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2137 ordered_query0200 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 60 31 184 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4424 ordered_query4051
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60 2 31 160 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4482 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1647_0254 :
    rowColumnCheck integerGrams directData pair1647 254 = true :=
  row_decoded_column integerGrams directData pair1647 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647 pair0254 31 66 3 59 0 0 0 0 0 pair_query1647.permutations pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1647 pair0254 1647 254 24 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3
    59 66 168 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 59 3 66 176 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2136 ordered_query0267 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 59 31 176 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4425 ordered_query3984
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 3 31 168 2 16 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4481 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_1647_0381 :
    rowColumnCheck integerGrams directData pair1647 381 = true :=
  row_decoded_column integerGrams directData pair1647 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0381 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1647 pair0381 31 66 5 61 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1647.permutations
    pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair0381 1647 381 24 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 61 66 36 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 61 5 66 60 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2138 ordered_query0401 First066Data.first066_mixed_map060
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 5 61 31 60 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4427 ordered_query4118 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 61 5 31 36 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4483 ordered_query0366
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_1647_0620 :
    rowColumnCheck integerGrams directData pair1647 620 = true :=
  row_decoded_column integerGrams directData pair1647 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0620 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1647 pair0620 31 66 9 62 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1647.permutations
    pair_query0620.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair0620 1647 620 24 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query0620 holo_map024 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 62 66 100 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 62 9 66 124 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2139 ordered_query0669 First066Data.first066_mixed_map124
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 9 62 31 124 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4431 ordered_query4185 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 62 9 31 100 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4484 ordered_query0634
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_1647_0843 :
    rowColumnCheck integerGrams directData pair1647 843 = true :=
  row_decoded_column integerGrams directData pair1647 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair0843 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1647 pair0843 31 66 13 63 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1647.permutations
    pair_query0843.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair0843 1647 843 24 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query0843 holo_map024 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 63 66 96 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 63 13 66 120 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2140 ordered_query0937 First066Data.first066_mixed_map120
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 13 63 31 120 4 5 4 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4435 ordered_query4252 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 63 13 31 96 2 16 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4485 ordered_query0902
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450 (by decide +kernel) )) scalar063_05)

theorem coefficient_1647_1050 :
    rowColumnCheck integerGrams directData pair1647 1050 = true :=
  row_decoded_column integerGrams directData pair1647 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1050 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1647 pair1050 31 66 17 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1647.permutations
    pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair1050 1647 1050 24 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 64 66 34 1 31 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2094 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 64 17 66 58 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2141 ordered_query1205
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 17 64 31 58 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4439 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 17 31 34 1 39 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4486 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581 (by decide +kernel) )) scalar063_00)

theorem coefficient_1647_1373 :
    rowColumnCheck integerGrams directData pair1647 1373 = true :=
  row_decoded_column integerGrams directData pair1647 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1373 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1647 pair1373 31 66 24 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1647.permutations
    pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair1373 1647 1373 24 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 65 66 2 1 31 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 65 24 66 26 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2142 ordered_query1674 First066Data.first066_mixed_map026
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 24 65 31 26 3 13 12 18 1 1 (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4446 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 65 24 31 2 1 39 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4487 ordered_query1639
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581 (by decide +kernel) )) scalar063_00)

theorem coefficient_1647_1647 :
    rowColumnCheck integerGrams directData pair1647 1647 = true :=
  row_decoded_column integerGrams directData pair1647 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1647 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647
    pair1647 31 66 31 66 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1647.permutations pair_query1647.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1647 pair1647 1647 1647 24 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query1647 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 66 66 0 0 31 66 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    31 66 24 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2143 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 66 31 24 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4453 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 31 31 0 0 66 31 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4488 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4453 (by decide +kernel) )) scalar063_06)

theorem coefficient_1647_1824 :
    rowColumnCheck integerGrams directData pair1647 1824 = true :=
  row_decoded_column integerGrams directData pair1647 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1824 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647 pair1824 31 66 37 48 0 0 0 0 0 pair_query1647.permutations pair_query1824.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1647 pair1824 1647 1824 24 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query1824 holo_map024 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 37 48 66 41 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 48 37 66 49 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2125 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 48 31 49 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4459 ordered_query3247
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 48 37 31 41 3 17 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4470 ordered_query2510 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_1647_1852 :
    rowColumnCheck integerGrams directData pair1647 1852 = true :=
  row_decoded_column integerGrams directData pair1647 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1852 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647 pair1852 31 66 38 47 0 0 0 0 0 pair_query1647.permutations pair_query1852.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1647 pair1852 1647 1852 24 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query1852 holo_map024 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 38 47 66 33 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2115 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 47 38 66 57 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2124 ordered_query2612 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 38 47 31 57 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4460 ordered_query3180
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 38 31 33 2 25 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4469 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_1647_1883 :
    rowColumnCheck integerGrams directData pair1647 1883 = true :=
  row_decoded_column integerGrams directData pair1647 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1883 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1647 pair1883 31 66 39 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1647.permutations
    pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData pair1647 pair1883 1647 1883 24 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1647
    pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 50 66 161 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2116 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 50 39 66 185 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2127 ordered_query2679 First066Data.first066_mixed_map185
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 39 50 31 185 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4461 ordered_query3381 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 50 39 31 161 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4472 ordered_query2644
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_1647_1909 :
    rowColumnCheck integerGrams directData pair1647 1909 = true :=
  row_decoded_column integerGrams directData pair1647 pair1909 1909 pair_query1909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1647 pair1909 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1647
    pair1909 31 66 40 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1647.permutations pair_query1909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1647 pair1909 1647 1909 24 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1647 pair_query1909 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 49 66 169 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2117 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 49
    40 66 177 3 4 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2126 ordered_query2746 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 49 31 177 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4462 ordered_query3314 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 49 40 31 169 3 17 10 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4471 ordered_query2711 First066Data.first066_mixed_map169
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )) scalar063_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
