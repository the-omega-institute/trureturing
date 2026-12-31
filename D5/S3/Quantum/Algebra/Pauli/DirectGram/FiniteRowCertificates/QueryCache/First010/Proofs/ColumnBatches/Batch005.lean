/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch005.coefficient_0651_0651
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0651_0651 :
    rowColumnCheck integerGrams directData pair0651 651 = true :=
  row_decoded_column integerGrams directData pair0651 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0651 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651
    pair0651 10 36 10 36 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0651.permutations pair_query0651.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0651 pair0651 651 651 172 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0651 holo_map172 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 36 36 0 0 10 36 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0706 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 10 36 172 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0706 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 36 10 172 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2422 ordered_query2422
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 10 10 0 0 36 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2422 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0651_0868 :
    rowColumnCheck integerGrams directData pair0651 868 = true :=
  row_decoded_column integerGrams directData pair0651 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0868 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651
    pair0868 10 36 14 35 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0651.permutations pair_query0868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0651 pair0868 651 868 172 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0868 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 35 36 4 1 22 26 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 14 36 168 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 35 10 168 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2426
    ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 14 10 4 1 36 32 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1472
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0651_1062 :
    rowColumnCheck integerGrams directData pair0651 1062 = true :=
  row_decoded_column integerGrams directData pair0651 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair1062 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651
    pair1062 10 36 18 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0651.permutations pair_query1062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0651 pair1062 651 1062 172 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0651 pair_query1062 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 27 36 70 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0688 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 18 36 234 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0697 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 27 10 234 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2430 ordered_query1819
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 18 10 70 2 27 12 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2439 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) )) scalar056_06)

theorem coefficient_0651_1155 :
    rowColumnCheck integerGrams directData pair0651 1155 = true :=
  row_decoded_column integerGrams directData pair0651 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair1155 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0651 pair1155 10 36 20 25 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0651.permutations
    pair_query1155.permutations (row_hnum_of_cached_queries integerGrams directData pair0651 pair1155 651 1155 172 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0651
    pair_query1155 holo_map172 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 25 36 202 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0690 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 20 36 102 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0695 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 25 10 102 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2432
    ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 20 10 202 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2437 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0652_0173 :
    rowColumnCheck integerGrams directData pair0652 173 = true :=
  row_decoded_column integerGrams directData pair0652 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0173 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652
    pair0173 10 37 2 42 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0652.permutations pair_query0173.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0652 pair0173 652 173 205 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0173 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 42 37 68 1 12 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 2 37 137 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 2 42 10 137 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2481 ordered_query2824 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 2 10 68 1 7 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0282 (by decide +kernel) )) scalar036_02)

theorem coefficient_0652_0424 :
    rowColumnCheck integerGrams directData pair0652 424 = true :=
  row_decoded_column integerGrams directData pair0652 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair0424 10 37 6 43 0 0 0 0 0 pair_query0652.permutations pair_query0424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair0424 652 424 205 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0424 holo_map205 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    43 37 64 1 22 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 43 6 37 141 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 43 10 141 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 6 10 64 1 7 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )) scalar065_10)

theorem coefficient_0652_0539 :
    rowColumnCheck integerGrams directData pair0652 539 = true :=
  row_decoded_column integerGrams directData pair0652 pair0539 539 pair_query0539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0539 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652
    pair0539 10 37 8 39 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0652.permutations pair_query0539.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0652 pair0539 652 539 205 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0539 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 39 37 136 1 12 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 8 37 69 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 8 39 10 69 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2487 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 8 10 136 1 7 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0282 (by decide +kernel) )) scalar036_02)

theorem coefficient_0652_0598 :
    rowColumnCheck integerGrams directData pair0652 598 = true :=
  row_decoded_column integerGrams directData pair0652 pair0598 598 pair_query0598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair0598 10 37 9 40 0 0 0 0 0 pair_query0652.permutations pair_query0598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair0598 652 598 205 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0598 holo_map205 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    40 37 128 1 22 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 40 9 37 77 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0710 ordered_query0640 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 9 40 10 77 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2488 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 9 10 128 1 7 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )) scalar065_10)

theorem coefficient_0652_0652 :
    rowColumnCheck integerGrams directData pair0652 652 = true :=
  row_decoded_column integerGrams directData pair0652 pair0652 652 pair_query0652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0652 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0652 pair0652 10 37 10 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0652.permutations
    pair_query0652.permutations (row_hnum_of_cached_queries integerGrams directData pair0652 pair0652 652 652 205 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0652
    pair_query0652 holo_map205 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 37 37 0 0 10 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0707 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 37 10 37 205 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0707 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 10 37 10 205 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2489 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 10 10 0 0 37 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2489 (by decide +kernel) )) scalar036_03)

theorem coefficient_0652_0709 :
    rowColumnCheck integerGrams directData pair0652 709 = true :=
  row_decoded_column integerGrams directData pair0652 pair0709 709 pair_query0709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair0709 10 37 11 38 0 0 0 0 0 pair_query0652.permutations pair_query0709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair0709 652 709 205 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0709 holo_map205 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 38 37 8 1 22 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 38 11 37 197 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0708 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 11 38 10 197 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2490 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 11 10 8 1 7 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )) scalar065_10)

theorem coefficient_0652_0874 :
    rowColumnCheck integerGrams directData pair0652 874 = true :=
  row_decoded_column integerGrams directData pair0652 pair0874 874 pair_query0874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair0874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair0874 10 37 14 41 0 0 0 0 0 pair_query0652.permutations pair_query0874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair0874 652 874 205 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query0874 holo_map205 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 41 37 4 1 22 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 14 37 201 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 41 10 201 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2493 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 14 10 4 1 7 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )) scalar065_10)

theorem coefficient_0652_2120 :
    rowColumnCheck integerGrams directData pair0652 2120 = true :=
  row_decoded_column integerGrams directData pair0652 pair2120 2120 pair_query2120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair2120 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair2120 10 37 49 62 0 0 0 0 0 pair_query0652.permutations pair_query2120.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair2120 652 2120 205 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query2120 holo_map205 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49
    62 37 85 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 49 37 152 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 49 62 10 152 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 49 10 85 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2541 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0652_2165 :
    rowColumnCheck integerGrams directData pair0652 2165 = true :=
  row_decoded_column integerGrams directData pair0652 pair2165 2165 pair_query2165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0652 pair2165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0652 pair2165 10 37 52 59 0 0 0 0 0 pair_query0652.permutations pair_query2165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0652 pair2165 652 2165 205 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0652 pair_query2165 holo_map205 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52
    59 37 153 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 52 37 84 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 59 10 84 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 52 10 153 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2538 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0653_0237 :
    rowColumnCheck integerGrams directData pair0653 237 = true :=
  row_decoded_column integerGrams directData pair0653 pair0237 237 pair_query0237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653 pair0237 10 38 3 42 0 0 0 0 0 pair_query0653.permutations pair_query0237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0653 pair0237 653 237 197 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0237 holo_map197 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    42 38 76 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 42 3 38 137 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0239 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 3 42 10 137 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2549 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 3 10 76 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0653_0484 :
    rowColumnCheck integerGrams directData pair0653 484 = true :=
  row_decoded_column integerGrams directData pair0653 pair0484 484 pair_query0484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0484 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653
    pair0484 10 38 7 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0653.permutations pair_query0484.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0653 pair0484 653 484 197 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0484
    holo_map197 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 43 38 72 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    43 7 38 141 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0713 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 43 10 141 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2553
    ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 7 10 72 2 5 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0653_0540 :
    rowColumnCheck integerGrams directData pair0653 540 = true :=
  row_decoded_column integerGrams directData pair0653 pair0540 540 pair_query0540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0540 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653 pair0540 10 38 8 40 0 0 0 0 0 pair_query0653.permutations pair_query0540.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0653 pair0540 653 540 197 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0540 holo_map197 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    40 38 136 1 12 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 40 8 38 77 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0710 ordered_query0574 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 8 40 10 77 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2554 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 8 10 136 1 27 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1082 (by decide +kernel) )) scalar065_10)

theorem coefficient_0653_0597 :
    rowColumnCheck integerGrams directData pair0653 597 = true :=
  row_decoded_column integerGrams directData pair0653 pair0597 597 pair_query0597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0597 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653
    pair0597 10 38 9 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0653.permutations pair_query0597.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0653 pair0597 653 597 197 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0597
    holo_map197 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 39 38 128 1 22 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    39 9 38 69 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 39 10 69 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2555
    ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 9 10 128 1 37 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1512
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0653_0653 :
    rowColumnCheck integerGrams directData pair0653 653 = true :=
  row_decoded_column integerGrams directData pair0653 pair0653 653 pair_query0653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0653 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653
    pair0653 10 38 10 38 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0653.permutations pair_query0653.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0653 pair0653 653 653 197 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0653 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 38 38 0 0 10 38 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38
    10 38 197 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0708 ordered_query0708 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 10 38 10 197 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2556
    ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 10 10 0 0 38 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2556 (by decide +kernel) )) scalar056_13)

theorem coefficient_0653_0708 :
    rowColumnCheck integerGrams directData pair0653 708 = true :=
  row_decoded_column integerGrams directData pair0653 pair0708 708 pair_query0708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653 pair0708 10 38 11 37 0 0 0 0 0 pair_query0653.permutations pair_query0708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0653 pair0708 653 708 197 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0653 pair_query0708 holo_map197 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 37 38 8 1 22 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0887 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 37 11 38 205 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query0775 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 11 37 10 205 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2557 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 11 10 8 1 17 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0653_0926 :
    rowColumnCheck integerGrams directData pair0653 926 = true :=
  row_decoded_column integerGrams directData pair0653 pair0926 926 pair_query0926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair0926 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0653 pair0926 10 38 15 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0653.permutations
    pair_query0926.permutations (row_hnum_of_cached_queries integerGrams directData pair0653 pair0926 653 926 197 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0653
    pair_query0926 holo_map197 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 41 38 12 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    41 15 38 201 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0711 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 41 10 201 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2561 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    41 15 10 12 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2587 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0167 (by decide +kernel) )) scalar056_02)

theorem coefficient_0653_2137 :
    rowColumnCheck integerGrams directData pair0653 2137 = true :=
  row_decoded_column integerGrams directData pair0653 pair2137 2137 pair_query2137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair2137 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0653
    pair2137 10 38 50 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0653.permutations pair_query2137.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0653 pair2137 653 2137 197 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0653 pair_query2137 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 62 38 93 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0720 ordered_query4192 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 50 38 152 2 3 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0732 ordered_query3388 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 62 10 152 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2596
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 62 50 10 93 3 14 10
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2608 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0653_2166 :
    rowColumnCheck integerGrams directData pair0653 2166 = true :=
  row_decoded_column integerGrams directData pair0653 pair2166 2166 pair_query2166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0653 pair2166 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0653 pair2166 10 38 52 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0653.permutations
    pair_query2166.permutations (row_hnum_of_cached_queries integerGrams directData pair0653 pair2166 653 2166 197 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0653
    pair_query2166 holo_map197 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 60 38 153 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0722 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 52 38 92 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0730 ordered_query3522 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 52 60 10 92 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2598
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 60 52 10 153 2 22 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2606 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0654_0042 :
    rowColumnCheck integerGrams directData pair0654 42 = true :=
  row_decoded_column integerGrams directData pair0654 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0042 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0654 pair0042 10 39 0 42 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0654.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair0042 654 42 69 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 42 39 204 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 0 39 137 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0712 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 42 10 137 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2613
    ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 0 10 204 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2655 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0654_0301 :
    rowColumnCheck integerGrams directData pair0654 301 = true :=
  row_decoded_column integerGrams directData pair0654 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654 pair0301 10 39 4 43 0 0 0 0 0 pair_query0654.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0654 pair0301 654 301 69 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4
    43 39 200 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 43 4 39 141 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 43 10 141 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2617 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 4 10 200 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_0654_0537 :
    rowColumnCheck integerGrams directData pair0654 537 = true :=
  row_decoded_column integerGrams directData pair0654 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0537 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0654 pair0537 10 39 8 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0654.permutations
    pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair0537 654 537 69 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 37 39 136 1 12 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    37 8 39 205 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0707 ordered_query0575 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 8 37 10 205 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2621
    ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 8 10 136 1 17 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0682
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0654_0596 :
    rowColumnCheck integerGrams directData pair0654 596 = true :=
  row_decoded_column integerGrams directData pair0654 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0596 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0654 pair0596 10 39 9 38 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0654.permutations
    pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair0596 654 596 69 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 38 39 128 1 22 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 38 9 39 197 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0708 ordered_query0642 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 9 38 10 197 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2622 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 38 9 10 128 1 27 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2651 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112 (by decide +kernel) )) scalar063_00)

theorem coefficient_0654_0654 :
    rowColumnCheck integerGrams directData pair0654 654 = true :=
  row_decoded_column integerGrams directData pair0654 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0654 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654
    pair0654 10 39 10 39 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0654.permutations pair_query0654.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0654 pair0654 654 654 69 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query0654 holo_map069 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 39 39 0 0 10 39 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 10 39 69 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 39 10 69 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2623 ordered_query2623
    mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 10 10 0 0 39 10 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2652 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2623 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0654_0711 :
    rowColumnCheck integerGrams directData pair0654 711 = true :=
  row_decoded_column integerGrams directData pair0654 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0711 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0654 pair0711 10 39 11 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0654.permutations
    pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair0711 654 711 69 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 40 39 8 1 22 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    40 11 39 77 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0710 ordered_query0776 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 11 40 10 77 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2624
    ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 11 10 8 1 27 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2653 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0654_0767 :
    rowColumnCheck integerGrams directData pair0654 767 = true :=
  row_decoded_column integerGrams directData pair0654 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654 pair0767 10 39 12 41 0 0 0 0 0 pair_query0654.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0654 pair0767 654 767 69 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 41 39 140 2 21 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 12 39 201 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 41 10 201 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2625 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 12 10 140 2 5 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_0654_1220 :
    rowColumnCheck integerGrams directData pair0654 1220 = true :=
  row_decoded_column integerGrams directData pair0654 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair1220 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0654 pair1220 10 39 21 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0654.permutations
    pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair1220 654 1220 69 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 44 39 138 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    44 21 39 207 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0714 ordered_query1446 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 21 44 10 207 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2634
    ordered_query2958 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 21 10 138 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2657 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0654_1515 :
    rowColumnCheck integerGrams directData pair0654 1515 = true :=
  row_decoded_column integerGrams directData pair0654 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair1515 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0654 pair1515 10 39 28 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0654.permutations
    pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair1515 654 1515 69 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 45 39 170 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0698 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    45 28 39 239 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0715 ordered_query1915 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 28 45 10 239 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2641
    ordered_query3025 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 28 10 170 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2658 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0654_1761 :
    rowColumnCheck integerGrams directData pair0654 1761 = true :=
  row_decoded_column integerGrams directData pair0654 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair1761 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0654 pair1761 10 39 35 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0654.permutations
    pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair1761 654 1761 69 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 46 39 168 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0705 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 46 35 39 237 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0716 ordered_query2384 mixed_map237 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 35 46 10 237 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2648 ordered_query3092 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    46 35 10 168 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2659 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0654_2083 :
    rowColumnCheck integerGrams directData pair0654 2083 = true :=
  row_decoded_column integerGrams directData pair0654 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654 pair2083 10 39 47 62 0 0 0 0 0 pair_query0654.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0654 pair2083 654 2083 69 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 47
    62 39 221 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query4193 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 47 39 152 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 62 10 152 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2660 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 62 47 10 221 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2675 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0654_2154 :
    rowColumnCheck integerGrams directData pair0654 2154 = true :=
  row_decoded_column integerGrams directData pair0654 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair2154 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654
    pair2154 10 39 51 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0654.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0654 pair2154 654 2154 69 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 63 39 217 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0721 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 51 39 156 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0733 ordered_query3456 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 63 10 156 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2664 ordered_query4231
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 51 10 217 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2676 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0654_2163 :
    rowColumnCheck integerGrams directData pair0654 2163 = true :=
  row_decoded_column integerGrams directData pair0654 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0654 pair2163 10 39 52 57 0 0 0 0 0 pair_query0654.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0654 pair2163 654 2163 69 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0654 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52
    57 39 153 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 52 39 220 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query3523 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 52 57 10 220 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2665 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 52 10 153 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2670 ordered_query3494
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0654_2181 :
    rowColumnCheck integerGrams directData pair0654 2181 = true :=
  row_decoded_column integerGrams directData pair0654 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0654 pair2181 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0654 pair2181 10 39 53 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0654.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair0654 pair2181 654 2181 69 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0654
    pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 61 39 157 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0723 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    61 53 39 216 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0731 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 61 10 216 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2666 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    61 53 10 157 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2674 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0655_0108 :
    rowColumnCheck integerGrams directData pair0655 108 = true :=
  row_decoded_column integerGrams directData pair0655 pair0108 108 pair_query0108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655 pair0108 10 40 1 42 0 0 0 0 0 pair_query0655.permutations pair_query0108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0655 pair0108 655 108 77 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0108 holo_map077 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 42
    40 196 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 42 1 40 137 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 42 10 137 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 1 10 196 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0655_0363 :
    rowColumnCheck integerGrams directData pair0655 363 = true :=
  row_decoded_column integerGrams directData pair0655 pair0363 363 pair_query0363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0363 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0655 pair0363 10 40 5 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0655.permutations
    pair_query0363.permutations (row_hnum_of_cached_queries integerGrams directData pair0655 pair0363 655 363 77 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0655
    pair_query0363 holo_map077 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 43 40 192 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    43 5 40 141 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0713 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 43 10 141 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2685
    ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 5 10 192 2 5 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2723 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0655_0538 :
    rowColumnCheck integerGrams directData pair0655 538 = true :=
  row_decoded_column integerGrams directData pair0655 pair0538 538 pair_query0538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655 pair0538 10 40 8 38 0 0 0 0 0 pair_query0655.permutations pair_query0538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0655 pair0538 655 538 77 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0538 holo_map077 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 38
    40 136 1 12 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 38 8 40 197 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0708 ordered_query0576 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 8 38 10 197 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2688 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 8 10 136 1 37 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1482 (by decide +kernel) )) scalar065_10)

theorem coefficient_0655_0595 :
    rowColumnCheck integerGrams directData pair0655 595 = true :=
  row_decoded_column integerGrams directData pair0655 pair0595 595 pair_query0595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0595 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655 pair0595 10 40 9 37 0 0 0 0 0 pair_query0655.permutations pair_query0595.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0655 pair0595 655 595 77 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0595 holo_map077 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 37
    40 128 1 22 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0887 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 37 9 40 205 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query0643 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 37 10 205 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2689 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 9 10 128 1 17 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0655_0655 :
    rowColumnCheck integerGrams directData pair0655 655 = true :=
  row_decoded_column integerGrams directData pair0655 pair0655 655 pair_query0655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0655 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655
    pair0655 10 40 10 40 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0655.permutations pair_query0655.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0655 pair0655 655 655 77 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0655 holo_map077 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 40 40 0 0 10 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 10 40 77 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0710 ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 10 40 10 77 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2690 ordered_query2690
    mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 10 10 0 0 40 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2720 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2690 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0655_0710 :
    rowColumnCheck integerGrams directData pair0655 710 = true :=
  row_decoded_column integerGrams directData pair0655 pair0710 710 pair_query0710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0710 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655
    pair0710 10 40 11 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0655.permutations pair_query0710.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0655 pair0710 655 710 77 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0710 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 39 40 8 1 22 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 11 40 69 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 39 10 69 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2691 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 11 10 8 1 37 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1512 (by decide +kernel) )) scalar036_01)

theorem coefficient_0655_0821 :
    rowColumnCheck integerGrams directData pair0655 821 = true :=
  row_decoded_column integerGrams directData pair0655 pair0821 821 pair_query0821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair0821 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655
    pair0821 10 40 13 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0655.permutations pair_query0821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0655 pair0821 655 821 77 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0655 pair_query0821 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 41 40 132 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 13 40 201 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0711 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 41 10 201 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2693 ordered_query2757
    mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 13 10 132 2 5 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_06)

theorem coefficient_0655_2102 :
    rowColumnCheck integerGrams directData pair0655 2102 = true :=
  row_decoded_column integerGrams directData pair0655 pair2102 2102 pair_query2102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair2102 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0655 pair2102 10 40 48 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0655.permutations
    pair_query2102.permutations (row_hnum_of_cached_queries integerGrams directData pair0655 pair2102 655 2102 77 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0655
    pair_query2102 holo_map077 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 62 40 213 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0718 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 48 40 152 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0732 ordered_query3256
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 62 10 152 2 27 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2728 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 62 48 10 213 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2742 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0655_2164 :
    rowColumnCheck integerGrams directData pair0655 2164 = true :=
  row_decoded_column integerGrams directData pair0655 pair2164 2164 pair_query2164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0655 pair2164 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0655
    pair2164 10 40 52 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0655.permutations pair_query2164.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0655 pair2164 655 2164 77 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0655 pair_query2164 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 58 40 153 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0722 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 52 40 212 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0728 ordered_query3524 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 52 58 10 212 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2732 ordered_query3896
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 52 10 153 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2738 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0656_0174 :
    rowColumnCheck integerGrams directData pair0656 174 = true :=
  row_decoded_column integerGrams directData pair0656 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656 pair0174 10 41 2 43 0 0 0 0 0 pair_query0656.permutations pair_query0174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0656 pair0174 656 174 201 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0174 holo_map201 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    43 41 68 1 12 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 43 2 41 141 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 2 43 10 141 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2749 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 2 10 68 1 27 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1082 (by decide +kernel) )) scalar065_10)

theorem coefficient_0656_0423 :
    rowColumnCheck integerGrams directData pair0656 423 = true :=
  row_decoded_column integerGrams directData pair0656 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0423 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656
    pair0423 10 41 6 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0656.permutations pair_query0423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0656 pair0423 656 423 201 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0423
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 42 41 64 1 22 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 6 41 137 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 6 42 10 137 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2753
    ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 6 10 64 1 37 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1512
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0656_0656 :
    rowColumnCheck integerGrams directData pair0656 656 = true :=
  row_decoded_column integerGrams directData pair0656 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0656 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656
    pair0656 10 41 10 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0656.permutations pair_query0656.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0656 pair0656 656 656 201 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0656 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 41 41 0 0 10 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41
    10 41 201 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0711 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 41 10 201 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2757
    ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 10 10 0 0 41 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2757 (by decide +kernel) )) scalar056_13)

theorem coefficient_0656_0765 :
    rowColumnCheck integerGrams directData pair0656 765 = true :=
  row_decoded_column integerGrams directData pair0656 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0765 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656 pair0765 10 41 12 39 0 0 0 0 0 pair_query0656.permutations pair_query0765.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0656 pair0765 656 765 201 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0765 holo_map201 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 39 41 140 2 21 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 39 12 41 69 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 39 10 69 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 12 10 140 2 14 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0656_0820 :
    rowColumnCheck integerGrams directData pair0656 820 = true :=
  row_decoded_column integerGrams directData pair0656 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0820 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656
    pair0820 10 41 13 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0656.permutations pair_query0820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0656 pair0820 656 820 201 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0820
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 40 41 132 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    40 13 41 77 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0710 ordered_query0912 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 40 10 77 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2760
    ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 13 10 132 2 14 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0656_0870 :
    rowColumnCheck integerGrams directData pair0656 870 = true :=
  row_decoded_column integerGrams directData pair0656 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0870 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656 pair0870 10 41 14 37 0 0 0 0 0 pair_query0656.permutations pair_query0870.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0656 pair0870 656 870 201 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0656 pair_query0870 holo_map201 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 37 41 4 1 22 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0887 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 37 14 41 205 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 37 10 205 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2761 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 14 10 4 1 17 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0656_0923 :
    rowColumnCheck integerGrams directData pair0656 923 = true :=
  row_decoded_column integerGrams directData pair0656 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair0923 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0656 pair0923 10 41 15 38 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0656.permutations
    pair_query0923.permutations (row_hnum_of_cached_queries integerGrams directData pair0656 pair0923 656 923 201 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0656
    pair_query0923 holo_map201 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 38 41 12 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    38 15 41 197 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0708 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 38 10 197 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2762 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    38 15 10 12 2 14 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2785 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0419 (by decide +kernel) )) scalar056_02)

theorem coefficient_0656_2121 :
    rowColumnCheck integerGrams directData pair0656 2121 = true :=
  row_decoded_column integerGrams directData pair0656 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair2121 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0656 pair2121 10 41 49 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0656.permutations
    pair_query2121.permutations (row_hnum_of_cached_queries integerGrams directData pair0656 pair2121 656 2121 201 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0656
    pair_query2121 holo_map201 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 63 41 85 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0719 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 49 41 156 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0733 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 63 10 156 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2796
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 63 49 10 85 2 22 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0656_2179 :
    rowColumnCheck integerGrams directData pair0656 2179 = true :=
  row_decoded_column integerGrams directData pair0656 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0656 pair2179 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0656
    pair2179 10 41 53 59 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0656.permutations pair_query2179.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0656 pair2179 656 2179 201 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0656 pair_query2179 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 59 41 157 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0723 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 53 41 84 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0729 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 59 10 84 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 59 53 10 157 3 15 13
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2806 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0657_0039 :
    rowColumnCheck integerGrams directData pair0657 39 = true :=
  row_decoded_column integerGrams directData pair0657 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0039 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0657 pair0039 10 42 0 39 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0657.permutations
    pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair0039 657 39 137 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 39 42 204 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    39 0 42 69 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0709 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 39 10 69 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2814
    ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 0 10 204 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2853 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0657_0106 :
    rowColumnCheck integerGrams directData pair0657 106 = true :=
  row_decoded_column integerGrams directData pair0657 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657 pair0106 10 42 1 40 0 0 0 0 0 pair_query0657.permutations pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0657 pair0106 657 106 137 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    1 40 42 196 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 40 1 42 77 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0710 ordered_query0109 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 1 40 10 77 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2815 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 1 10 196 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0657_0168 :
    rowColumnCheck integerGrams directData pair0657 168 = true :=
  row_decoded_column integerGrams directData pair0657 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0168 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0657 pair0168 10 42 2 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0657.permutations
    pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair0168 657 168 137 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 37 42 68 1 12 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    37 2 42 205 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0707 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 2 37 10 205 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2816
    ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 2 10 68 1 17 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0682
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0657_0233 :
    rowColumnCheck integerGrams directData pair0657 233 = true :=
  row_decoded_column integerGrams directData pair0657 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657 pair0233 10 42 3 38 0 0 0 0 0 pair_query0657.permutations pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0657 pair0233 657 233 137 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 38 42 76 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 38 3 42 197 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0708 ordered_query0243 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 3 38 10 197 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2817 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 3 10 76 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0657_0422 :
    rowColumnCheck integerGrams directData pair0657 422 = true :=
  row_decoded_column integerGrams directData pair0657 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0422 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0657 pair0422 10 42 6 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0657.permutations
    pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair0422 657 422 137 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 41 42 64 1 22 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 6 42 201 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0711 ordered_query0444 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 41 10 201 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2820 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 6 10 64 1 27 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2855 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112 (by decide +kernel) )) scalar063_00)

theorem coefficient_0657_0657 :
    rowColumnCheck integerGrams directData pair0657 657 = true :=
  row_decoded_column integerGrams directData pair0657 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0657 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657
    pair0657 10 42 10 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0657.permutations pair_query0657.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0657 pair0657 657 657 137 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query0657 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 42 42 0 0 10 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42
    10 42 137 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 10 42 10 137 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2824
    ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 10 10 0 0 42 10 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2824 (by decide +kernel) )) scalar063_06)

theorem coefficient_0657_0876 :
    rowColumnCheck integerGrams directData pair0657 876 = true :=
  row_decoded_column integerGrams directData pair0657 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair0876 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0657 pair0876 10 42 14 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0657.permutations
    pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair0876 657 876 137 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 43 42 4 1 22 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    43 14 42 141 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0713 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 43 10 141 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2828
    ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 14 10 4 1 27 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2857 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0657_1079 :
    rowColumnCheck integerGrams directData pair0657 1079 = true :=
  row_decoded_column integerGrams directData pair0657 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair1079 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0657 pair1079 10 42 18 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0657.permutations
    pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair1079 657 1079 137 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 44 42 70 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    44 18 42 207 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0714 ordered_query1248 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 18 44 10 207 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2832
    ordered_query2958 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 18 10 70 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2858 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0657_1395 :
    rowColumnCheck integerGrams directData pair0657 1395 = true :=
  row_decoded_column integerGrams directData pair0657 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair1395 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0657 pair1395 10 42 25 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0657.permutations
    pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair1395 657 1395 137 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 45 42 102 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0695 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    45 25 42 239 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0715 ordered_query1717 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 25 45 10 239 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2839
    ordered_query3025 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 25 10 102 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2859 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0657_1662 :
    rowColumnCheck integerGrams directData pair0657 1662 = true :=
  row_decoded_column integerGrams directData pair0657 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair1662 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0657 pair1662 10 42 32 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0657.permutations
    pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair1662 657 1662 137 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 46 42 100 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0702 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 46 32 42 237 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0716 ordered_query2186 mixed_map237 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 32 46 10 237 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2846 ordered_query3092 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    46 32 10 100 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2860 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0657_2080 :
    rowColumnCheck integerGrams directData pair0657 2080 = true :=
  row_decoded_column integerGrams directData pair0657 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair2080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657 pair2080 10 42 47 59 0 0 0 0 0 pair_query0657.permutations pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0657 pair2080 657 2080 137 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    47 59 42 221 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 47 42 84 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 59 10 84 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 47 10 221 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2873 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0657_2100 :
    rowColumnCheck integerGrams directData pair0657 2100 = true :=
  row_decoded_column integerGrams directData pair0657 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair2100 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657
    pair2100 10 42 48 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0657.permutations pair_query2100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0657 pair2100 657 2100 137 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query2100 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 60 42 213 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0718 ordered_query4062 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 48 42 92 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0730 ordered_query3258 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 48 60 10 92 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2862 ordered_query4030
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 60 48 10 213 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2874 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
