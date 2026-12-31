/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch001.coefficient_0903_0852
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0903_0852 :
    rowColumnCheck integerGrams directData pair0903 852 = true :=
  row_decoded_column integerGrams directData pair0903 pair0852 852 pair_query0852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0852 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903
    pair0852 15 18 14 19 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0903.permutations pair_query0852.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0903 pair0852 903 852 74 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0852 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 19 18 8 1 33 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 14 18 66 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1024 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 19 15 66 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1220 ordered_query1288 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 14 15 8 1 24 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983 (by decide +kernel) )) scalar036_01)

theorem coefficient_0903_0903 :
    rowColumnCheck integerGrams directData pair0903 903 = true :=
  row_decoded_column integerGrams directData pair0903 pair0903 903 pair_query0903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0903 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903
    pair0903 15 18 15 18 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0903.permutations pair_query0903.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0903 pair0903 903 903 74 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0903 holo_map074 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 18 18 0 0 15 18 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 15 18 74 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 18 15 74 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1221 ordered_query1221 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 15 15 0 0 18 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1224 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1221 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0903_1344 :
    rowColumnCheck integerGrams directData pair0903 1344 = true :=
  row_decoded_column integerGrams directData pair0903 pair1344 1344 pair_query1344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair1344 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903
    pair1344 15 18 24 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0903.permutations pair_query1344.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0903 pair1344 903 1344 74 3 4 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0903 pair_query1344 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 36 18 234 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1029 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 24 18 160 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 24 36 15 160 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1230
    ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 24 15 234 3 14 9
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1242 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0903_1539 :
    rowColumnCheck integerGrams directData pair0903 1539 = true :=
  row_decoded_column integerGrams directData pair0903 pair1539 1539 pair_query1539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair1539 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0903 pair1539 15 18 29 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0903.permutations
    pair_query1539.permutations (row_hnum_of_cached_queries integerGrams directData pair0903 pair1539 903 1539 74 3 4 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0903
    pair_query1539 holo_map074 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 31 18 162 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1034 ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    31 29 18 232 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1036 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 31 15 232 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1235 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 29 15 162 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1237 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0904_0022 :
    rowColumnCheck integerGrams directData pair0904 22 = true :=
  row_decoded_column integerGrams directData pair0904 pair0022 22 pair_query0022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0022 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0904 pair0022 15 19 0 22 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0904.permutations
    pair_query0022.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair0022 904 22 66 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query0022 holo_map066 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 22 19 192 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 0 19 130 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1027 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 0 22 15 130 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1273
    ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 0 15 192 2 2 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1295 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0904_0279 :
    rowColumnCheck integerGrams directData pair0904 279 = true :=
  row_decoded_column integerGrams directData pair0904 pair0279 279 pair_query0279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0279 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904 pair0279 15 19 4 21 0 0 0 0 0 pair_query0904.permutations pair_query0279.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0904 pair0279 904 279 66 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query0279 holo_map066 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    21 19 196 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 21 4 19 134 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1026 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 4 21 15 134 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1277 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 4 15 196 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )) scalar065_10)

theorem coefficient_0904_0520 :
    rowColumnCheck integerGrams directData pair0904 520 = true :=
  row_decoded_column integerGrams directData pair0904 pair0520 520 pair_query0520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0520 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904 pair0520 15 19 8 20 0 0 0 0 0 pair_query0904.permutations pair_query0520.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0904 pair0520 904 520 66 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query0520 holo_map066 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    20 19 132 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 20 8 19 198 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query0555 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 8 20 15 198 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1281 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 8 15 132 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )) scalar065_10)

theorem coefficient_0904_0742 :
    rowColumnCheck integerGrams directData pair0904 742 = true :=
  row_decoded_column integerGrams directData pair0904 pair0742 742 pair_query0742.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0742 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0904 pair0742 15 19 12 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0904.permutations
    pair_query0742.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair0742 904 742 66 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query0742 holo_map066 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 16 19 128 1 13 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 12 19 194 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1021 ordered_query0823 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 12 16 15 194 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1285
    ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 12 15 128 1 14 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0563
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0904_0797 :
    rowColumnCheck integerGrams directData pair0904 797 = true :=
  row_decoded_column integerGrams directData pair0904 pair0797 797 pair_query0797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0797 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0904 pair0797 15 19 13 17 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0904.permutations
    pair_query0797.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair0797 904 797 66 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query0797 holo_map066 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 17 19 136 1 33 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 17 13 19 202 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1022 ordered_query0890 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 13 17 15 202 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1286 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 17 13 15 136 1 34 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1290 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383 (by decide +kernel) )) scalar063_00)

theorem coefficient_0904_0851 :
    rowColumnCheck integerGrams directData pair0904 851 = true :=
  row_decoded_column integerGrams directData pair0904 pair0851 851 pair_query0851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0851 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0904 pair0851 15 19 14 18 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0904.permutations
    pair_query0851.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair0851 904 851 66 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query0851 holo_map066 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 18 19 8 1 33 24 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    18 14 19 74 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1023 ordered_query0957 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 14 18 15 74 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1287
    ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 14 15 8 1 34 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1291 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0904_0904 :
    rowColumnCheck integerGrams directData pair0904 904 = true :=
  row_decoded_column integerGrams directData pair0904 pair0904 904 pair_query0904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair0904 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904
    pair0904 15 19 15 19 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0904.permutations pair_query0904.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0904 pair0904 904 904 66 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query0904 holo_map066 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 19 19 0 0 15 19 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 15 19 66 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 19 15 66 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1288 ordered_query1288
    mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 15 15 0 0 19 15 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1292 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1288 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0904_1301 :
    rowColumnCheck integerGrams directData pair0904 1301 = true :=
  row_decoded_column integerGrams directData pair0904 pair1301 1301 pair_query1301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair1301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904 pair1301 15 19 23 36 0 0 0 0 0 pair_query0904.permutations pair_query1301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0904 pair1301 904 1301 66 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query1301 holo_map066 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 23
    36 19 226 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 23 19 160 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 23 36 15 160 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1296 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 36 23 15 226 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1309 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0904_1466 :
    rowColumnCheck integerGrams directData pair0904 1466 = true :=
  row_decoded_column integerGrams directData pair0904 pair1466 1466 pair_query1466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair1466 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0904 pair1466 15 19 27 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0904.permutations
    pair_query1466.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair1466 904 1466 66 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query1466 holo_map066 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 35 19 230 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1032 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 35 27 19 164 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1040 ordered_query1828 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 35 15 164 3 16 12 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1300 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 19 35 27 15 230 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1308 ordered_query1824 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0904_1504 :
    rowColumnCheck integerGrams directData pair0904 1504 = true :=
  row_decoded_column integerGrams directData pair0904 pair1504 1504 pair_query1504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair1504 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904
    pair1504 15 19 28 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0904.permutations pair_query1504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0904 pair1504 904 1504 66 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query1504 holo_map066
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 34 19 166 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1033 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 28 19 228 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1039 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 34 15 228 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1301 ordered_query2293
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 34 28 15 166 3 14 12 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1307 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0904_1538 :
    rowColumnCheck integerGrams directData pair0904 1538 = true :=
  row_decoded_column integerGrams directData pair0904 pair1538 1538 pair_query1538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair1538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0904 pair1538 15 19 29 30 0 0 0 0 0 pair_query0904.permutations pair_query1538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0904 pair1538 904 1538 66 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0904 pair_query1538 holo_map066 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29
    30 19 162 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 29 19 224 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 30 15 224 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1302 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 30 29 15 162 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query1958
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0904_1979 :
    rowColumnCheck integerGrams directData pair0904 1979 = true :=
  row_decoded_column integerGrams directData pair0904 pair1979 1979 pair_query1979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair1979 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0904 pair1979 15 19 43 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0904.permutations
    pair_query1979.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair1979 904 1979 66 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query1979 holo_map066 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 44 19 129 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    44 43 19 195 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1049 ordered_query2900 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 43 44 15 195 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1316
    ordered_query2963 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 43 15 129 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1317 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0904_2174 :
    rowColumnCheck integerGrams directData pair0904 2174 = true :=
  row_decoded_column integerGrams directData pair0904 pair2174 2174 pair_query2174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair2174 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0904 pair2174 15 19 53 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0904.permutations
    pair_query2174.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair2174 904 2174 66 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query2174 holo_map066 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 54 19 145 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1058 ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    54 53 19 211 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1059 ordered_query3570 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 53 54 15 211 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1326
    ordered_query3633 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 53 15 145 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1327 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0904_2269 :
    rowColumnCheck integerGrams directData pair0904 2269 = true :=
  row_decoded_column integerGrams directData pair0904 pair2269 2269 pair_query2269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0904 pair2269 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0904 pair2269 15 19 63 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0904.permutations
    pair_query2269.permutations (row_hnum_of_cached_queries integerGrams directData pair0904 pair2269 904 2269 66 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0904
    pair_query2269 holo_map066 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 64 19 144 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1068 ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 64 63 19 210 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1069 ordered_query4240 mixed_map210 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 63 64 15 210 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1336 ordered_query4303 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    64 63 15 144 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1337 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0905_0216 :
    rowColumnCheck integerGrams directData pair0905 216 = true :=
  row_decoded_column integerGrams directData pair0905 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905 pair0216 15 20 3 21 0 0 0 0 0 pair_query0905.permutations pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0905 pair0216 905 216 198 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    21 20 64 1 13 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 21 3 20 134 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1026 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 3 21 15 134 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 3 15 64 1 34 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) )) scalar065_10)

theorem coefficient_0905_0463 :
    rowColumnCheck integerGrams directData pair0905 463 = true :=
  row_decoded_column integerGrams directData pair0905 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0463 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905
    pair0463 15 20 7 22 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0905.permutations pair_query0463.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0905 pair0463 905 463 198 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0463
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 22 20 68 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 7 20 130 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1027 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 22 15 130 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1347
    ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 7 15 68 1 24 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0905_0519 :
    rowColumnCheck integerGrams directData pair0905 519 = true :=
  row_decoded_column integerGrams directData pair0905 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0519 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905 pair0519 15 20 8 19 0 0 0 0 0 pair_query0905.permutations pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0905 pair0519 905 519 198 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    19 20 132 2 25 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 19 8 20 66 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 19 15 66 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 8 15 132 2 11 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

theorem coefficient_0905_0576 :
    rowColumnCheck integerGrams directData pair0905 576 = true :=
  row_decoded_column integerGrams directData pair0905 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0576 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905
    pair0576 15 20 9 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0905.permutations pair_query0576.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0905 pair0576 905 576 198 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0576
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 18 20 140 2 27 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    18 9 20 74 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1023 ordered_query0623 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 9 18 15 74 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1349
    ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 9 15 140 2 11 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0905_0632 :
    rowColumnCheck integerGrams directData pair0905 632 = true :=
  row_decoded_column integerGrams directData pair0905 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0632 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0905 pair0632 15 20 10 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0905.permutations
    pair_query0632.permutations (row_hnum_of_cached_queries integerGrams directData pair0905 pair0632 905 632 198 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0905
    pair_query0632 holo_map198 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 17 20 12 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    17 10 20 202 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1022 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 17 15 202 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1350 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    17 10 15 12 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1357 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0330 (by decide +kernel) )) scalar056_02)

theorem coefficient_0905_0687 :
    rowColumnCheck integerGrams directData pair0905 687 = true :=
  row_decoded_column integerGrams directData pair0905 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905 pair0687 15 20 11 16 0 0 0 0 0 pair_query0905.permutations pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0905 pair0687 905 687 198 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 16 20 4 1 33 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 16 11 20 194 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 16 15 194 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1351 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 11 15 4 1 14 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

theorem coefficient_0905_0905 :
    rowColumnCheck integerGrams directData pair0905 905 = true :=
  row_decoded_column integerGrams directData pair0905 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair0905 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905
    pair0905 15 20 15 20 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0905.permutations pair_query0905.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0905 pair0905 905 905 198 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0905 pair_query0905 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 20 20 0 0 15 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20
    15 20 198 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 20 15 198 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1355
    ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 15 15 0 0 20 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1360 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1355 (by decide +kernel) )) scalar056_13)

theorem coefficient_0905_1426 :
    rowColumnCheck integerGrams directData pair0905 1426 = true :=
  row_decoded_column integerGrams directData pair0905 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair1426 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0905
    pair1426 15 20 26 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0905.permutations pair_query1426.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0905 pair1426 905 1426 198 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0905 pair_query1426 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 35 20 98 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1031 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 26 20 164 3 6 14 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1040 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 35 15 164 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1366 ordered_query2360
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 26 15 98 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1375 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0905_1503 :
    rowColumnCheck integerGrams directData pair0905 1503 = true :=
  row_decoded_column integerGrams directData pair0905 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0905 pair1503 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0905 pair1503 15 20 28 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0905.permutations
    pair_query1503.permutations (row_hnum_of_cached_queries integerGrams directData pair0905 pair1503 905 1503 198 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0905
    pair_query1503 holo_map198 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 33 20 166 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1033 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 28 20 96 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1038 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 33 15 96 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1368 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 33 28 15 166 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1373 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0906_0215 :
    rowColumnCheck integerGrams directData pair0906 215 = true :=
  row_decoded_column integerGrams directData pair0906 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906 pair0215 15 21 3 20 0 0 0 0 0 pair_query0906.permutations pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0906 pair0215 906 215 134 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 20
    21 64 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 20 3 21 198 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 20 15 198 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 3 15 64 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_0906_0277 :
    rowColumnCheck integerGrams directData pair0906 277 = true :=
  row_decoded_column integerGrams directData pair0906 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906 pair0277 15 21 4 19 0 0 0 0 0 pair_query0906.permutations pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0906 pair0277 906 277 134 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 19
    21 196 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 19 4 21 66 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 19 15 66 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 4 15 196 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0283
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

theorem coefficient_0906_0338 :
    rowColumnCheck integerGrams directData pair0906 338 = true :=
  row_decoded_column integerGrams directData pair0906 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0338 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0906 pair0338 15 21 5 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0906.permutations
    pair_query0338.permutations (row_hnum_of_cached_queries integerGrams directData pair0906 pair0338 906 338 134 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0906
    pair_query0338 holo_map134 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 18 21 204 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    18 5 21 74 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1023 ordered_query0356 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 18 15 74 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1412
    ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 5 15 204 2 11 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1425 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0906_0398 :
    rowColumnCheck integerGrams directData pair0906 398 = true :=
  row_decoded_column integerGrams directData pair0906 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0398 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906
    pair0398 15 21 6 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0906.permutations pair_query0398.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0906 pair0398 906 398 134 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0398 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 17 21 76 2 27 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 6 21 202 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1022 ordered_query0423 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 17 15 202 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1413 ordered_query1154
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 6 15 76 2 11 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) )) scalar056_06)

theorem coefficient_0906_0457 :
    rowColumnCheck integerGrams directData pair0906 457 = true :=
  row_decoded_column integerGrams directData pair0906 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906 pair0457 15 21 7 16 0 0 0 0 0 pair_query0906.permutations pair_query0457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0906 pair0457 906 457 134 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0457 holo_map134 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 16
    21 68 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 16 7 21 194 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 16 15 194 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1414 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 7 15 68 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

theorem coefficient_0906_0693 :
    rowColumnCheck integerGrams directData pair0906 693 = true :=
  row_decoded_column integerGrams directData pair0906 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0693 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906
    pair0693 15 21 11 22 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0906.permutations pair_query0693.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0906 pair0693 906 693 134 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0693 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 22 21 4 1 33 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1016 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 11 21 130 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1027 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 22 15 130 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1418 ordered_query1489
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 11 15 4 1 24 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983 (by decide +kernel) )) scalar036_01)

theorem coefficient_0906_0906 :
    rowColumnCheck integerGrams directData pair0906 906 = true :=
  row_decoded_column integerGrams directData pair0906 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair0906 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906
    pair0906 15 21 15 21 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0906.permutations pair_query0906.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0906 pair0906 906 906 134 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0906 pair_query0906 holo_map134 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 21 21 0 0 15 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 15 21 134 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1026 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 21 15 134 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1422 ordered_query1422
    mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 15 15 0 0 21 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1428 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1422 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0906_1425 :
    rowColumnCheck integerGrams directData pair0906 1425 = true :=
  row_decoded_column integerGrams directData pair0906 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair1425 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0906 pair1425 15 21 26 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0906.permutations
    pair_query1425.permutations (row_hnum_of_cached_queries integerGrams directData pair0906 pair1425 906 1425 134 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0906
    pair_query1425 holo_map134 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 34 21 98 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1031 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    34 26 21 228 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1039 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 34 15 228 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1433 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 26 15 98 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1441 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0906_1464 :
    rowColumnCheck integerGrams directData pair0906 1464 = true :=
  row_decoded_column integerGrams directData pair0906 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0906 pair1464 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0906
    pair1464 15 21 27 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0906.permutations pair_query1464.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0906 pair1464 906 1464 134 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0906 pair_query1464 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 33 21 230 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1032 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 27 21 96 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 33 15 96 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1434
    ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 27 15 230 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1440 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0907_0019 :
    rowColumnCheck integerGrams directData pair0907 19 = true :=
  row_decoded_column integerGrams directData pair0907 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0019 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0907 pair0019 15 22 0 19 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0907.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair0019 907 19 130 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 19 22 192 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    19 0 22 66 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1024 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 19 15 66 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1474
    ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 0 15 192 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1493 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0907_0084 :
    rowColumnCheck integerGrams directData pair0907 84 = true :=
  row_decoded_column integerGrams directData pair0907 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907 pair0084 15 22 1 18 0 0 0 0 0 pair_query0907.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0907 pair0084 907 84 130 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1
    18 22 200 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 18 1 22 74 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query0089 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 1 18 15 74 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1475 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 1 15 200 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0907_0148 :
    rowColumnCheck integerGrams directData pair0907 148 = true :=
  row_decoded_column integerGrams directData pair0907 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907 pair0148 15 22 2 17 0 0 0 0 0 pair_query0907.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0907 pair0148 907 148 130 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    2 17 22 72 2 19 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 17 2 22 202 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 2 17 15 202 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 2 15 72 2 11 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0907_0211 :
    rowColumnCheck integerGrams directData pair0907 211 = true :=
  row_decoded_column integerGrams directData pair0907 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0211 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0907 pair0211 15 22 3 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0907.permutations
    pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair0211 907 211 130 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 16 22 64 1 13 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 3 22 194 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1021 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 16 15 194 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1477
    ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 3 15 64 1 14 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0563
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0907_0461 :
    rowColumnCheck integerGrams directData pair0907 461 = true :=
  row_decoded_column integerGrams directData pair0907 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0461 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0907 pair0461 15 22 7 20 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0907.permutations
    pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair0461 907 461 130 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 20 22 68 1 33 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1012 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 20 7 22 198 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1025 ordered_query0491 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 20 15 198 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1481 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 20 7 15 68 1 34 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1494 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383 (by decide +kernel) )) scalar063_00)

theorem coefficient_0907_0692 :
    rowColumnCheck integerGrams directData pair0907 692 = true :=
  row_decoded_column integerGrams directData pair0907 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0692 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0907 pair0692 15 22 11 21 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0907.permutations
    pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair0692 907 692 130 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 21 22 4 1 33 24 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1016 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    21 11 22 134 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1026 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 21 15 134 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1485
    ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 11 15 4 1 34 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1495 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0907_0907 :
    rowColumnCheck integerGrams directData pair0907 907 = true :=
  row_decoded_column integerGrams directData pair0907 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair0907 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907
    pair0907 15 22 15 22 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0907.permutations pair_query0907.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0907 pair0907 907 907 130 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query0907 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 22 22 0 0 15 22 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22
    15 22 130 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 22 15 130 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1489
    ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 15 15 0 0 22 15 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1496 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1489 (by decide +kernel) )) scalar063_06)

theorem coefficient_0907_1298 :
    rowColumnCheck integerGrams directData pair0907 1298 = true :=
  row_decoded_column integerGrams directData pair0907 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907 pair1298 15 22 23 33 0 0 0 0 0 pair_query0907.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0907 pair1298 907 1298 130 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    23 33 22 226 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 23 22 96 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 33 15 96 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33 23 15 226 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1507 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0907_1340 :
    rowColumnCheck integerGrams directData pair0907 1340 = true :=
  row_decoded_column integerGrams directData pair0907 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair1340 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0907 pair1340 15 22 24 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0907.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair1340 907 1340 130 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 32 22 234 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1029 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 32 24 22 104 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1037 ordered_query1630 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 24 32 15 104 3 17 9 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1498 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 32 24 15 234 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1506 ordered_query1623 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0907_1381 :
    rowColumnCheck integerGrams directData pair0907 1381 = true :=
  row_decoded_column integerGrams directData pair0907 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair1381 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907
    pair1381 15 22 25 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0907.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0907 pair1381 907 1381 130 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 31 22 106 3 4 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1030 ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 25 22 232 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1036 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 31 15 232 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1499 ordered_query2092
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 31 25 15 106 3 15 9 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1505 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0907_1421 :
    rowColumnCheck integerGrams directData pair0907 1421 = true :=
  row_decoded_column integerGrams directData pair0907 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0907 pair1421 15 22 26 30 0 0 0 0 0 pair_query0907.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0907 pair1421 907 1421 130 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0907 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    26 30 22 98 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 26 22 224 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 30 15 224 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1500 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30 26 15 98 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1757
    mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0907_1904 :
    rowColumnCheck integerGrams directData pair0907 1904 = true :=
  row_decoded_column integerGrams directData pair0907 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair1904 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0907 pair1904 15 22 40 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0907.permutations
    pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair1904 907 1904 130 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 44 22 65 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1045 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    44 40 22 195 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1049 ordered_query2702 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 40 44 15 195 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1514
    ordered_query2963 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 44 40 15 65 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1518 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0907_2129 :
    rowColumnCheck integerGrams directData pair0907 2129 = true :=
  row_decoded_column integerGrams directData pair0907 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair2129 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0907 pair2129 15 22 50 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0907.permutations
    pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair2129 907 2129 130 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 54 22 81 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1055 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    54 50 22 211 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1059 ordered_query3372 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 50 54 15 211 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1524
    ordered_query3633 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54 50 15 81 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1528 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0907_2254 :
    rowColumnCheck integerGrams directData pair0907 2254 = true :=
  row_decoded_column integerGrams directData pair0907 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0907 pair2254 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0907 pair2254 15 22 60 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0907.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair0907 pair2254 907 2254 130 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0907
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 64 22 80 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1065 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 64 60 22 210 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1069 ordered_query4042 mixed_map210 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 60 64 15 210 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1534 ordered_query4303 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    64 60 15 80 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1538 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0908_0224 :
    rowColumnCheck integerGrams directData pair0908 224 = true :=
  row_decoded_column integerGrams directData pair0908 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0224 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908
    pair0224 15 23 3 29 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0908.permutations pair_query0224.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0908 pair0224 908 224 226 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0224 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 29 23 64 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 3 23 162 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1034 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 3 29 15 162 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1544 ordered_query1958 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 3 15 64 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0908_0469 :
    rowColumnCheck integerGrams directData pair0908 469 = true :=
  row_decoded_column integerGrams directData pair0908 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0469 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair0469 15 23 7 28 0 0 0 0 0 pair_query0908.permutations pair_query0469.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair0469 908 469 226 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0469 holo_map226 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    28 23 68 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 28 7 23 166 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1033 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 28 15 166 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1548 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 7 15 68 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0908_0698 :
    rowColumnCheck integerGrams directData pair0908 698 = true :=
  row_decoded_column integerGrams directData pair0908 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0698 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair0698 15 23 11 27 0 0 0 0 0 pair_query0908.permutations pair_query0698.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair0698 908 698 226 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0698 holo_map226 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 27 23 4 1 33 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 27 11 23 230 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1032 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 27 15 230 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1552 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 11 15 4 1 5 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0908_0752 :
    rowColumnCheck integerGrams directData pair0908 752 = true :=
  row_decoded_column integerGrams directData pair0908 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0752 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908
    pair0752 15 23 12 26 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0908.permutations pair_query0752.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0908 pair0752 908 752 226 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0752 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 26 23 128 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 12 23 98 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1031 ordered_query0827 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 12 26 15 98 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1553 ordered_query1757 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 12 15 128 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0908_0805 :
    rowColumnCheck integerGrams directData pair0908 805 = true :=
  row_decoded_column integerGrams directData pair0908 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0805 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair0805 15 23 13 25 0 0 0 0 0 pair_query0908.permutations pair_query0805.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair0805 908 805 226 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0805 holo_map226 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 25 23 136 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 25 13 23 106 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query0894 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 13 25 15 106 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1554 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 13 15 136 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0908_0857 :
    rowColumnCheck integerGrams directData pair0908 857 = true :=
  row_decoded_column integerGrams directData pair0908 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0857 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair0857 15 23 14 24 0 0 0 0 0 pair_query0908.permutations pair_query0857.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair0857 908 857 226 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query0857 holo_map226 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 24 23 8 1 33 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 24 14 23 234 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query0961 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 14 24 15 234 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1555 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 14 15 8 1 5 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0908_0908 :
    rowColumnCheck integerGrams directData pair0908 908 = true :=
  row_decoded_column integerGrams directData pair0908 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair0908 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0908 pair0908 15 23 15 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0908.permutations
    pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData pair0908 pair0908 908 908 226 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0908
    pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 23 23 0 0 15 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 23 15 23 226 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 23 15 226 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1556 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 15 15 0 0 23 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1556 (by decide +kernel) )) scalar036_03)

theorem coefficient_0908_1119 :
    rowColumnCheck integerGrams directData pair0908 1119 = true :=
  row_decoded_column integerGrams directData pair0908 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair1119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair1119 15 23 19 36 0 0 0 0 0 pair_query0908.permutations pair_query1119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair1119 908 1119 226 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query1119 holo_map226 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    19 36 23 66 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query2435 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 19 23 160 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 36 15 160 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 36 19 15 66 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1577 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0908_1254 :
    rowColumnCheck integerGrams directData pair0908 1254 = true :=
  row_decoded_column integerGrams directData pair0908 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0908 pair1254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0908 pair1254 15 23 22 33 0 0 0 0 0 pair_query0908.permutations pair_query1254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0908 pair1254 908 1254 226 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0908 pair_query1254 holo_map226 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 33 23 130 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 22 23 96 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1497 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 22 33 15 96 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1563 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 22 15 130 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1574 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0909_0160 :
    rowColumnCheck integerGrams directData pair0909 160 = true :=
  row_decoded_column integerGrams directData pair0909 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909 pair0160 15 24 2 29 0 0 0 0 0 pair_query0909.permutations pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0909 pair0160 909 160 234 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    29 24 72 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 29 2 24 162 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 29 15 162 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1610 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 2 15 72 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0909_0409 :
    rowColumnCheck integerGrams directData pair0909 409 = true :=
  row_decoded_column integerGrams directData pair0909 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0409 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909
    pair0409 15 24 6 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0909.permutations pair_query0409.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0909 pair0409 909 409 234 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0409
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 28 24 76 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    28 6 24 166 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1033 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 28 15 166 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1614
    ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 6 15 76 2 3 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0909_0642 :
    rowColumnCheck integerGrams directData pair0909 642 = true :=
  row_decoded_column integerGrams directData pair0909 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0642 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0909 pair0642 15 24 10 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0909.permutations
    pair_query0642.permutations (row_hnum_of_cached_queries integerGrams directData pair0909 pair0642 909 642 234 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0909
    pair_query0642 holo_map234 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 27 24 12 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    27 10 24 230 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1032 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 27 15 230 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1618 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    27 10 15 12 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1635 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) )) scalar056_02)

theorem coefficient_0909_0751 :
    rowColumnCheck integerGrams directData pair0909 751 = true :=
  row_decoded_column integerGrams directData pair0909 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909 pair0751 15 24 12 25 0 0 0 0 0 pair_query0909.permutations pair_query0751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0909 pair0751 909 751 234 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0751 holo_map234 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 25 24 128 1 13 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 25 12 24 106 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1030 ordered_query0828 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 12 25 15 106 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1620 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 12 15 128 1 35 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0909_0806 :
    rowColumnCheck integerGrams directData pair0909 806 = true :=
  row_decoded_column integerGrams directData pair0909 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0806 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909
    pair0806 15 24 13 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0909.permutations pair_query0806.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0909 pair0806 909 806 234 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0806
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 26 24 136 1 33 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    26 13 24 98 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1031 ordered_query0895 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 13 26 15 98 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1621
    ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 13 15 136 1 25 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0909_0856 :
    rowColumnCheck integerGrams directData pair0909 856 = true :=
  row_decoded_column integerGrams directData pair0909 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909 pair0856 15 24 14 23 0 0 0 0 0 pair_query0909.permutations pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0909 pair0856 909 856 234 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 23 24 8 1 33 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 23 14 24 226 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query0962 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 23 15 226 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1622 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 14 15 8 1 15 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0909_0909 :
    rowColumnCheck integerGrams directData pair0909 909 = true :=
  row_decoded_column integerGrams directData pair0909 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair0909 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909
    pair0909 15 24 15 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0909.permutations pair_query0909.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0909 pair0909 909 909 234 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0909 pair_query0909 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 24 24 0 0 15 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24
    15 24 234 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1029 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 15 24 15 234 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1623
    ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 15 15 0 0 24 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1623 (by decide +kernel) )) scalar056_13)

theorem coefficient_0909_1071 :
    rowColumnCheck integerGrams directData pair0909 1071 = true :=
  row_decoded_column integerGrams directData pair0909 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair1071 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0909
    pair1071 15 24 18 36 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0909.permutations pair_query1071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0909 pair1071 909 1071 234 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0909 pair_query1071
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 36 24 74 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1023 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 18 24 160 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 36 15 160 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1626 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 36 18 15 74 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1644 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0909_1253 :
    rowColumnCheck integerGrams directData pair0909 1253 = true :=
  row_decoded_column integerGrams directData pair0909 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0909 pair1253 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0909 pair1253 15 24 22 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0909.permutations
    pair_query1253.permutations (row_hnum_of_cached_queries integerGrams directData pair0909 pair1253 909 1253 234 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0909
    pair_query1253 holo_map234 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 32 24 130 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    32 22 24 104 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1037 ordered_query1498 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 22 32 15 104 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1630
    ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 32 22 15 130 2 23 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1640 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0910_0095 :
    rowColumnCheck integerGrams directData pair0910 95 = true :=
  row_decoded_column integerGrams directData pair0910 pair0095 95 pair_query0095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0910 pair0095 15 25 1 29 0 0 0 0 0 pair_query0910.permutations pair_query0095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0910 pair0095 910 95 106 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0910 pair_query0095 holo_map106 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 29
    25 200 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 29 1 25 162 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query0092 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 29 15 162 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1676 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 1 15 200 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0910_0348 :
    rowColumnCheck integerGrams directData pair0910 348 = true :=
  row_decoded_column integerGrams directData pair0910 pair0348 348 pair_query0348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0910 pair0348 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0910 pair0348 15 25 5 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0910.permutations
    pair_query0348.permutations (row_hnum_of_cached_queries integerGrams directData pair0910 pair0348 910 348 106 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0910
    pair_query0348 holo_map106 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 28 25 204 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    28 5 25 166 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1033 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 28 15 166 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1680
    ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 5 15 204 2 3 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1703 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106
    (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
