/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch003.coefficient_1014_0814
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1014_0814 :
    rowColumnCheck integerGrams directData pair1014 814 = true :=
  row_decoded_column integerGrams directData pair1014 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0814 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014
    pair0814 17 28 13 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1014.permutations pair_query0814.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1014 pair0814 1014 814 108 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1014 pair_query0814
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 34 28 66 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1152 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    34 13 28 46 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1173 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 34 17 46 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1889
    ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 13 17 66 2 22 2 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1014_1014 :
    rowColumnCheck integerGrams directData pair1014 1014 = true :=
  row_decoded_column integerGrams directData pair1014 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair1014 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014
    pair1014 17 28 17 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1014.permutations pair_query1014.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1014 pair1014 1014 1014 108 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1014 pair_query1014 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 28 28 0 0 17 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28
    17 28 108 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1167 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 28 17 108 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1893
    ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 17 17 0 0 28 17 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1893 (by decide +kernel) )) scalar056_13)

theorem coefficient_1014_1200 :
    rowColumnCheck integerGrams directData pair1014 1200 = true :=
  row_decoded_column integerGrams directData pair1014 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair1200 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014
    pair1200 17 28 21 24 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1014.permutations pair_query1200.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1014 pair1200 1014 1200 108 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1014 pair_query1200
    holo_map108 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 24 28 76 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1160 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 21 28 32 1 31 35 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1163 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 24 17 32 1 25 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1897
    ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 21 17 76 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1900 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1015_0102 :
    rowColumnCheck integerGrams directData pair1015 102 = true :=
  row_decoded_column integerGrams directData pair1015 pair0102 102 pair_query0102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015 pair0102 17 29 1 36 0 0 0 0 0 pair_query1015.permutations pair_query0102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1015 pair0102 1015 102 104 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1015 pair_query0102 holo_map104 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 36 29 2 1 11 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 36 1 29 106 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1175 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 36 17 106 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 1 17 2 1 26 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query0084
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

theorem coefficient_1015_0355 :
    rowColumnCheck integerGrams directData pair1015 355 = true :=
  row_decoded_column integerGrams directData pair1015 pair0355 355 pair_query0355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0355 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015
    pair0355 17 29 5 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1015.permutations pair_query0355.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1015 pair0355 1015 355 104 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1015 pair_query0355
    holo_map104 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 35 29 6 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1144 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 5 29 110 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1174 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 35 17 110 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1948 ordered_query2362
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 5 17 6 2 23 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) )) scalar056_06)

theorem coefficient_1015_0592 :
    rowColumnCheck integerGrams directData pair1015 592 = true :=
  row_decoded_column integerGrams directData pair1015 pair0592 592 pair_query0592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0592 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1015 pair0592 17 29 9 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1015.permutations
    pair_query0592.permutations (row_hnum_of_cached_queries integerGrams directData pair1015 pair0592 1015 592 104 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1015
    pair_query0592 holo_map104 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 34 29 70 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1148 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    34 9 29 46 3 14 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1173 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 34 17 46 3 13 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1952
    ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 9 17 70 2 23 2 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1977 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1015_0757 :
    rowColumnCheck integerGrams directData pair1015 757 = true :=
  row_decoded_column integerGrams directData pair1015 pair0757 757 pair_query0757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0757 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015 pair0757 17 29 12 31 0 0 0 0 0 pair_query1015.permutations pair_query0757.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1015 pair0757 1015 757 104 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1015 pair_query0757 holo_map104 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    12 31 29 74 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 12 29 34 1 21 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 31 17 34 1 16 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query2094
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 12 17 74 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1974 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1015_0810 :
    rowColumnCheck integerGrams directData pair1015 810 = true :=
  row_decoded_column integerGrams directData pair1015 pair0810 810 pair_query0810.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0810 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015 pair0810 17 29 13 30 0 0 0 0 0 pair_query1015.permutations pair_query0810.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1015 pair0810 1015 810 104 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1015 pair_query0810 holo_map104 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    13 30 29 66 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1152 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 13 29 42 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 30 17 42 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1956 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 13 17 66 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query0888 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1015_0866 :
    rowColumnCheck integerGrams directData pair1015 866 = true :=
  row_decoded_column integerGrams directData pair1015 pair0866 866 pair_query0866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0866 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1015 pair0866 17 29 14 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1015.permutations
    pair_query0866.permutations (row_hnum_of_cached_queries integerGrams directData pair1015 pair0866 1015 866 104 3 8 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1015
    pair_query0866 holo_map104 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 33 29 194 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1153 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    33 14 29 170 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1172 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 33 17 170 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1957
    ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 14 17 194 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1976 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1015_0917 :
    rowColumnCheck integerGrams directData pair1015 917 = true :=
  row_decoded_column integerGrams directData pair1015 pair0917 917 pair_query0917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair0917 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015
    pair0917 17 29 15 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1015.permutations pair_query0917.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1015 pair0917 1015 917 104 3 8 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1015 pair_query0917 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 32 29 202 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1154 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 15 29 162 2 23 4 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 32 17 162 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1958 ordered_query2161
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 15 17 202 3 15 4 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1975 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1015_1015 :
    rowColumnCheck integerGrams directData pair1015 1015 = true :=
  row_decoded_column integerGrams directData pair1015 pair1015 1015 pair_query1015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair1015 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015
    pair1015 17 29 17 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1015.permutations pair_query1015.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1015 pair1015 1015 1015 104 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1015 pair_query1015 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 29 29 0 0 17 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29
    17 29 104 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1168 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 29 17 104 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1960
    ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 17 17 0 0 29 17 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1960 (by decide +kernel) )) scalar056_13)

theorem coefficient_1015_1245 :
    rowColumnCheck integerGrams directData pair1015 1245 = true :=
  row_decoded_column integerGrams directData pair1015 pair1245 1245 pair_query1245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1015 pair1245 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1015
    pair1245 17 29 22 24 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1015.permutations pair_query1245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1015 pair1245 1015 1245 104 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1015 pair_query1245
    holo_map104 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 24 29 72 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1161 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 22 29 32 1 31 36 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1163 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 24 17 32 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1965
    ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 22 17 72 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1967 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1016_0024 :
    rowColumnCheck integerGrams directData pair1016 24 = true :=
  row_decoded_column integerGrams directData pair1016 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0024 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair0024 17 30 0 24 0 0 0 0 0 pair_query1016.permutations pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair0024 1016 24 42 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    0 24 30 10 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1139 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 0 30 32 1 31 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 24 17 32 1 10 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1625
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 0 17 10 2 24 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2034 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_0089 :
    rowColumnCheck integerGrams directData pair1016 89 = true :=
  row_decoded_column integerGrams directData pair1016 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair0089 17 30 1 23 0 0 0 0 0 pair_query1016.permutations pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair0089 1016 89 42 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 23 30 2 1 11 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0460 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 23 1 30 40 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 23 17 40 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2011 ordered_query1558
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 1 17 2 1 30 1 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_0157 :
    rowColumnCheck integerGrams directData pair1016 157 = true :=
  row_decoded_column integerGrams directData pair1016 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0157 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016
    pair0157 17 30 2 26 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1016.permutations pair_query0157.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1016 pair0157 1016 157 42 2 11 8 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0157 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 26 30 130 2 19 21 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query1141 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 26 2 30 168 2 26 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1165 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 26 17 168 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2012
    ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 2 17 130 2 24 8 28
    1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2036 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680
    (by decide +kernel) )) scalar056_08)

theorem coefficient_1016_0220 :
    rowColumnCheck integerGrams directData pair1016 220 = true :=
  row_decoded_column integerGrams directData pair1016 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0220 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1016 pair0220 17 30 3 25 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1016.permutations
    pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData pair1016 pair0220 1016 220 42 2 11 9 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1016
    pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 25 30 138 2 18 21 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1142 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    25 3 30 160 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1164 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 25 17 160 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2013 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 25 3 17 138 2 24 9 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2035 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_03)

theorem coefficient_1016_0347 :
    rowColumnCheck integerGrams directData pair1016 347 = true :=
  row_decoded_column integerGrams directData pair1016 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0347 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair0347 17 30 5 27 0 0 0 0 0 pair_query1016.permutations pair_query0347.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair0347 1016 347 42 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0347 holo_map042 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    5 27 30 6 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1144 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 27 5 30 44 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1166 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 27 17 44 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 5 17 6 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query0352 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_0586 :
    rowColumnCheck integerGrams directData pair1016 586 = true :=
  row_decoded_column integerGrams directData pair1016 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0586 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair0586 17 30 9 28 0 0 0 0 0 pair_query1016.permutations pair_query0586.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair0586 1016 586 42 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0586 holo_map042 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    9 28 30 70 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1148 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 28 9 30 108 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1167 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 28 17 108 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 9 17 70 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query0620 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_0809 :
    rowColumnCheck integerGrams directData pair1016 809 = true :=
  row_decoded_column integerGrams directData pair1016 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0809 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair0809 17 30 13 29 0 0 0 0 0 pair_query1016.permutations pair_query0809.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair0809 1016 809 42 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query0809 holo_map042 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    13 29 30 66 2 11 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1152 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 29 13 30 104 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1168 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 29 17 104 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 13 17 66 2 24 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query0888 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_0967 :
    rowColumnCheck integerGrams directData pair1016 967 = true :=
  row_decoded_column integerGrams directData pair1016 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair0967 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1016 pair0967 17 30 16 31 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1016.permutations
    pair_query0967.permutations (row_hnum_of_cached_queries integerGrams directData pair1016 pair0967 1016 967 42 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1016 pair_query0967 holo_map042 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 31 30 8 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1155 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 16 30 34 1 21 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1170 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0860 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 31 17 34 1 30 31 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 16 17 8 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2041
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) )) scalar056_09)

theorem coefficient_1016_1016 :
    rowColumnCheck integerGrams directData pair1016 1016 = true :=
  row_decoded_column integerGrams directData pair1016 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair1016 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1016 pair1016 17 30 17 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1016.permutations
    pair_query1016.permutations (row_hnum_of_cached_queries integerGrams directData pair1016 pair1016 1016 1016 42 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1016 pair_query1016 holo_map042 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 30 30 0 0 17 30 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1156 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1169 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 17 30 42 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1169 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 30 17 42 2 24 24 28 (-1) (-1) 63739462047788371925818057320
    63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2027 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 30 17 17 0 0 30 17 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1156
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2027 (by decide +kernel) )) scalar056_14)

theorem coefficient_1016_1068 :
    rowColumnCheck integerGrams directData pair1016 1068 = true :=
  row_decoded_column integerGrams directData pair1016 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair1068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair1068 17 30 18 33 0 0 0 0 0 pair_query1016.permutations pair_query1068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair1068 1016 1068 42 2 11 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query1068 holo_map042 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 17 18 33 30 128 1 34 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 33 18 30 170 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1172 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 33 17 170 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query2228 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 18 17 128 1 6 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2043 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_1115 :
    rowColumnCheck integerGrams directData pair1016 1115 = true :=
  row_decoded_column integerGrams directData pair1016 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair1115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair1115 17 30 19 32 0 0 0 0 0 pair_query1016.permutations pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair1115 1016 1115 42 2 11 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 17 19 32 30 136 1 24 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 32 19 30 162 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 32 17 162 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query2161 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 19 17 136 1 6 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2042 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_1850 :
    rowColumnCheck integerGrams directData pair1016 1850 = true :=
  row_decoded_column integerGrams directData pair1016 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair1850 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair1850 17 30 38 45 0 0 0 0 0 pair_query1016.permutations pair_query1850.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair1850 1016 1850 42 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query1850 holo_map042 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 38 45 30 3 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1177 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 45 38 30 41 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1184 ordered_query2576 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 38 45 17 41 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2048 ordered_query3032
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 38 17 3 2 9 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query2563 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_2095 :
    rowColumnCheck integerGrams directData pair1016 2095 = true :=
  row_decoded_column integerGrams directData pair1016 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair2095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair2095 17 30 48 55 0 0 0 0 0 pair_query1016.permutations pair_query2095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair2095 1016 2095 42 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query2095 holo_map042 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 48 55 30 19 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1187 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 55 48 30 57 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1194 ordered_query3246 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 48 55 17 57 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2058 ordered_query3702
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 55 48 17 19 2 9 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2065 ordered_query3233 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_1016_2240 :
    rowColumnCheck integerGrams directData pair1016 2240 = true :=
  row_decoded_column integerGrams directData pair1016 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1016 pair2240 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1016 pair2240 17 30 58 65 0 0 0 0 0 pair_query1016.permutations pair_query2240.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1016 pair2240 1016 2240 42 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1016 pair_query2240 holo_map042 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 58 65 30 18 2 2 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1197 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 65 58 30 56 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1204 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 58 65 17 56 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query4372
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 65 58 17 18 2 9 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2075 ordered_query3903 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0023 :
    rowColumnCheck integerGrams directData pair1017 23 = true :=
  row_decoded_column integerGrams directData pair1017 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0023 17 31 0 23 0 0 0 0 0 pair_query1017.permutations pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0023 1017 23 34 1 11 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    0 23 31 10 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1139 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 23 0 31 40 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 23 17 40 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2077 ordered_query1558
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 0 17 10 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2100 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0090 :
    rowColumnCheck integerGrams directData pair1017 90 = true :=
  row_decoded_column integerGrams directData pair1017 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0090 17 31 1 24 0 0 0 0 0 pair_query1017.permutations pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0090 1017 90 34 1 11 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 24 31 2 1 11 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0461 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 1 31 32 1 31 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 24 17 32 1 11 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1625
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 1 17 2 1 31 1 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1241 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0156 :
    rowColumnCheck integerGrams directData pair1017 156 = true :=
  row_decoded_column integerGrams directData pair1017 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0156 17 31 2 25 0 0 0 0 0 pair_query1017.permutations pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0156 1017 156 34 1 11 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    2 25 31 130 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 25 2 31 160 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1164 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 25 17 160 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query1692
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 2 17 130 2 27 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2102 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0221 :
    rowColumnCheck integerGrams directData pair1017 221 = true :=
  row_decoded_column integerGrams directData pair1017 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0221 17 31 3 26 0 0 0 0 0 pair_query1017.permutations pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0221 1017 221 34 1 11 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    3 26 31 138 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 26 3 31 168 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1165 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 26 17 168 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query1759
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 3 17 138 2 26 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0285 :
    rowColumnCheck integerGrams directData pair1017 285 = true :=
  row_decoded_column integerGrams directData pair1017 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0285 17 31 4 27 0 0 0 0 0 pair_query1017.permutations pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0285 1017 285 34 1 11 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    4 27 31 14 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 27 4 31 44 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1166 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 27 17 44 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 4 17 14 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2104 ordered_query0285 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0528 :
    rowColumnCheck integerGrams directData pair1017 528 = true :=
  row_decoded_column integerGrams directData pair1017 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0528 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0528 17 31 8 28 0 0 0 0 0 pair_query1017.permutations pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0528 1017 528 34 1 11 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    8 28 31 78 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 28 8 31 108 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1167 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 28 17 108 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 8 17 78 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2105 ordered_query0553 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0755 :
    rowColumnCheck integerGrams directData pair1017 755 = true :=
  row_decoded_column integerGrams directData pair1017 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0755 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair0755 17 31 12 29 0 0 0 0 0 pair_query1017.permutations pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair0755 1017 755 34 1 11 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    12 29 31 74 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 29 12 31 104 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1168 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 29 17 104 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2089 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 12 17 74 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2106 ordered_query0821 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_0966 :
    rowColumnCheck integerGrams directData pair1017 966 = true :=
  row_decoded_column integerGrams directData pair1017 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair0966 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair0966 17 31 16 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1017.permutations
    pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair0966 1017 966 34 1 11 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 30 31 8 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1155 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 16 31 42 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1169 ordered_query1103 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 30 17 42 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2093 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 30 16 17 8 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2107 ordered_query1089 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1017_1017 :
    rowColumnCheck integerGrams directData pair1017 1017 = true :=
  row_decoded_column integerGrams directData pair1017 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1017 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017
    pair1017 17 31 17 31 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1017.permutations pair_query1017.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1017 pair1017 1017 1017 34 1 11 11 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query1017 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 31 31 0 0 17 31 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31
    17 31 34 1 21 21 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0861 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 31 17 34 1 31 31 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2094 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 31 17 17 0 0 31 17 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1156 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2094 (by decide +kernel) )) scalar065_14)

theorem coefficient_1017_1067 :
    rowColumnCheck integerGrams directData pair1017 1067 = true :=
  row_decoded_column integerGrams directData pair1017 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1067 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair1067 17 31 18 32 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1017.permutations
    pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair1067 1017 1067 34 1 11 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1017
    pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 32 31 128 1 34 26 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1157 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    32 18 31 162 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1171 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 32 17 162 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2095
    ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 18 17 128 1 36 24 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2109 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1464
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1017_1116 :
    rowColumnCheck integerGrams directData pair1017 1116 = true :=
  row_decoded_column integerGrams directData pair1017 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1116 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair1116 17 31 19 33 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1017.permutations
    pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair1116 1017 1116 34 1 11 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1017
    pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 33 31 136 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1158 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    33 19 31 170 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1172 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 33 17 170 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2096
    ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 19 17 136 1 26 34 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2110 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1017_1164 :
    rowColumnCheck integerGrams directData pair1017 1164 = true :=
  row_decoded_column integerGrams directData pair1017 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1164 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair1164 17 31 20 34 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair1164 1017 1164 34 1 11 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 34 31 12 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1159 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 34 20 31 46 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1173 ordered_query1371 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 34 17 46 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2097 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 34 20 17 12 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2111 ordered_query1357 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1017_1211 :
    rowColumnCheck integerGrams directData pair1017 1211 = true :=
  row_decoded_column integerGrams directData pair1017 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1211 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair1211 17 31 21 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair1211 1017 1211 34 1 11 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 35 31 76 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1160 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 35 21 31 110 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1174 ordered_query1438 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 35 17 110 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2098 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 35 21 17 76 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2112 ordered_query1424 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1017_1257 :
    rowColumnCheck integerGrams directData pair1017 1257 = true :=
  row_decoded_column integerGrams directData pair1017 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1257 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair1257 17 31 22 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair1257 1017 1257 34 1 11 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 36 31 72 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1161 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 36 22 31 106 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1175 ordered_query1505 mixed_map106
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 36 17 106 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2099 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 36 22 17 72 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2113 ordered_query1491 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1017_1821 :
    rowColumnCheck integerGrams directData pair1017 1821 = true :=
  row_decoded_column integerGrams directData pair1017 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair1821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair1821 17 31 37 45 0 0 0 0 0 pair_query1017.permutations pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair1821 1017 1821 34 1 11 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 37 45 31 11 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1176 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 45 37 31 41 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1184 ordered_query2510 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 37 45 17 41 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query3032
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 45 37 17 11 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2122 ordered_query2496 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_2004 :
    rowColumnCheck integerGrams directData pair1017 2004 = true :=
  row_decoded_column integerGrams directData pair1017 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair2004 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair2004 17 31 44 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair2004 1017 2004 34 1 11 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 46 31 9 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1183 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 46 44 31 43 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1185 ordered_query2979 mixed_map043
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 44 46 17 43 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2121 ordered_query3099 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 46 44 17 9 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2123 ordered_query2965 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1017_2076 :
    rowColumnCheck integerGrams directData pair1017 2076 = true :=
  row_decoded_column integerGrams directData pair1017 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair2076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair2076 17 31 47 55 0 0 0 0 0 pair_query1017.permutations pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair2076 1017 2076 34 1 11 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 47 55 31 27 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1186 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 55 47 31 57 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1194 ordered_query3180 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 47 55 17 57 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2124 ordered_query3702
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 55 47 17 27 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2132 ordered_query3166 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_2189 :
    rowColumnCheck integerGrams directData pair1017 2189 = true :=
  row_decoded_column integerGrams directData pair1017 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair2189 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair2189 17 31 54 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair2189 1017 2189 34 1 11 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 56 31 25 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1193 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 56 54 31 59 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1195 ordered_query3649 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 54 56 17 59 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2131 ordered_query3769 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 56 54 17 25 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2133 ordered_query3635 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1017_2231 :
    rowColumnCheck integerGrams directData pair1017 2231 = true :=
  row_decoded_column integerGrams directData pair1017 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair2231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1017 pair2231 17 31 57 65 0 0 0 0 0 pair_query1017.permutations pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1017 pair2231 1017 2231 34 1 11 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1017 pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 57 65 31 26 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1196 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 65 57 31 56 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1204 ordered_query3850 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 57 65 17 56 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query4372
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 65 57 17 26 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2142 ordered_query3836 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1017_2274 :
    rowColumnCheck integerGrams directData pair1017 2274 = true :=
  row_decoded_column integerGrams directData pair1017 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1017 pair2274 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1017 pair2274 17 31 64 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1017.permutations
    pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData pair1017 pair2274 1017 2274 34 1 11 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1017 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 64 66 31 24 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1203 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 66 64 31 58 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1205 ordered_query4319
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 64 66 17 58 3 6 13 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2141 ordered_query4439 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66 64 17 24 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2143
    ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1018_0026 :
    rowColumnCheck integerGrams directData pair1018 26 = true :=
  row_decoded_column integerGrams directData pair1018 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0026 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1018 pair0026 17 32 0 26 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1018.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair1018 pair0026 1018 26 162 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1018
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 26 32 10 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1139 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    26 0 32 168 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1165 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 26 17 168 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 26 0 17 10 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2170 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_10)

theorem coefficient_1018_0091 :
    rowColumnCheck integerGrams directData pair1018 91 = true :=
  row_decoded_column integerGrams directData pair1018 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018 pair0091 17 32 1 25 0 0 0 0 0 pair_query1018.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1018 pair0091 1018 91 162 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 25 32 2 1 11 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 25 1 32 160 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1164 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 25 17 160 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query1692
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 1 17 2 1 32 1 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2169 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) )) scalar065_10)

theorem coefficient_1018_0155 :
    rowColumnCheck integerGrams directData pair1018 155 = true :=
  row_decoded_column integerGrams directData pair1018 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018 pair0155 17 32 2 24 0 0 0 0 0 pair_query1018.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1018 pair0155 1018 155 162 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 2 24 32 130 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 2 32 32 1 31 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 24 17 32 1 12 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1625
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 2 17 130 2 26 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2168 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1018_0218 :
    rowColumnCheck integerGrams directData pair1018 218 = true :=
  row_decoded_column integerGrams directData pair1018 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0218 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair0218 17 32 3 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1018.permutations pair_query0218.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair0218 1018 218 162 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0218 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 23 32 138 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1142 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 23 3 32 40 2 25 9 28 (-1)
    1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1162 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 23 17 40 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2147
    ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 3 17 138 2 25 9 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2167 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1018_0468 :
    rowColumnCheck integerGrams directData pair1018 468 = true :=
  row_decoded_column integerGrams directData pair1018 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0468 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair0468 17 32 7 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query0468.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair0468 1018 468 162 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0468 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 27 32 142 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1146 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27 7 32 44 3 16 4 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1166 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 27 17 44 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2151 ordered_query1826
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 7 17 142 3 16 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2171 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_01)

theorem coefficient_1018_0699 :
    rowColumnCheck integerGrams directData pair1018 699 = true :=
  row_decoded_column integerGrams directData pair1018 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0699 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair0699 17 32 11 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query0699.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair0699 1018 699 162 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0699 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 28 32 206 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1150 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 28 11 32 108 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1167 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 28 17 108 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2155 ordered_query1893
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 11 17 206 3 16 4 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2172 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1018_0914 :
    rowColumnCheck integerGrams directData pair1018 914 = true :=
  row_decoded_column integerGrams directData pair1018 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0914 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair0914 17 32 15 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query0914.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair0914 1018 914 162 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0914 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 29 32 202 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1154 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 15 32 104 3 16 4 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1168 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 29 17 104 3 9 15 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2159 ordered_query1960
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 15 17 202 3 16 4 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2173 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1018_0969 :
    rowColumnCheck integerGrams directData pair1018 969 = true :=
  row_decoded_column integerGrams directData pair1018 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018 pair0969 17 32 16 33 0 0 0 0 0 pair_query1018.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1018 pair0969 1018 969 162 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 16 33 32 8 1 14 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 33 16 32 170 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1172 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 33 17 170 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query2228 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 16 17 8 1 26 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) )) scalar065_10)

theorem coefficient_1018_1018 :
    rowColumnCheck integerGrams directData pair1018 1018 = true :=
  row_decoded_column integerGrams directData pair1018 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1018 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair1018 17 32 17 32 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1018.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair1018 1018 1018 162 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 32 32 0 0 17 32 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32
    17 32 162 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 32 17 162 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2161
    ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 17 17 0 0 32 17 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2161 (by decide +kernel) )) scalar056_15)

theorem coefficient_1018_1066 :
    rowColumnCheck integerGrams directData pair1018 1066 = true :=
  row_decoded_column integerGrams directData pair1018 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1066 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1018 pair1066 17 32 18 31 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1018.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair1018 pair1066 1018 1066 162 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1018
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 31 32 128 1 34 36 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1157 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 18 32 34 1 21 22 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1170 ordered_query1238
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0862 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 31 17 34 1 32 31 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2162 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 18 17 128 1 26 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2175
    ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) )) scalar056_11)

theorem coefficient_1018_1113 :
    rowColumnCheck integerGrams directData pair1018 1113 = true :=
  row_decoded_column integerGrams directData pair1018 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018 pair1113 17 32 19 30 0 0 0 0 0 pair_query1018.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1018 pair1113 1018 1113 162 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 19 30 32 136 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 19 32 42 2 21 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 30 17 42 2 26 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2163 ordered_query2027 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 19 17 136 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2174 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1018_1905 :
    rowColumnCheck integerGrams directData pair1018 1905 = true :=
  row_decoded_column integerGrams directData pair1018 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair1905 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair1905 17 32 40 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query1905.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair1905 1018 1905 162 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query1905 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 40 45 32 139 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1179 ordered_query3047 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 45 40 32 41 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1184 ordered_query2712 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 40 45 17 41 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2184
    ordered_query3032 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 45 40 17 139 3 6 10
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2189 ordered_query2697 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1018_2130 :
    rowColumnCheck integerGrams directData pair1018 2130 = true :=
  row_decoded_column integerGrams directData pair1018 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair2130 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair2130 17 32 50 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query2130.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair2130 1018 2130 162 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query2130 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 50 55 32 155 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1189 ordered_query3717 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 55 50 32 57 3 6 10 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1194 ordered_query3382 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 50 55 17 57 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2194
    ordered_query3702 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 55 50 17 155 3 6 10
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2199 ordered_query3367 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1018_2255 :
    rowColumnCheck integerGrams directData pair1018 2255 = true :=
  row_decoded_column integerGrams directData pair1018 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1018 pair2255 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1018
    pair2255 17 32 60 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1018.permutations pair_query2255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1018 pair2255 1018 2255 162 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1018 pair_query2255 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 60 65 32 154 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1199 ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 65
    60 32 56 3 6 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1204 ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 60 65 17 56 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2204 ordered_query4372 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 65 60 17 154 3 6 10 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2209 ordered_query4037 First066Data.first066_mixed_map154
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_1019_0025 :
    rowColumnCheck integerGrams directData pair1019 25 = true :=
  row_decoded_column integerGrams directData pair1019 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0025 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1019
    pair0025 17 33 0 25 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1019.permutations pair_query0025.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1019 pair0025 1019 25 170 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0025 holo_map170 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 25 33 10 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1139
    ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25 0 33 160 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1164 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 25 17 160 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2211
    ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 0 17 10 2 27 0 28
    1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2236 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1019_0092 :
    rowColumnCheck integerGrams directData pair1019 92 = true :=
  row_decoded_column integerGrams directData pair1019 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1019 pair0092 17 33 1 26 0 0 0 0 0 pair_query1019.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1019 pair0092 1019 92 170 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 26 33 2 1 11 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0463 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 26 1 33 168 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1165 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 26 17 168 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query1759
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 1 17 2 1 33 1 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2237 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1321 (by decide +kernel) )) scalar065_10)

theorem coefficient_1019_0154 :
    rowColumnCheck integerGrams directData pair1019 154 = true :=
  row_decoded_column integerGrams directData pair1019 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0154 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1019 pair0154 17 33 2 23 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1019.permutations
    pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData pair1019 pair0154 1019 154 170 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1019
    pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 23 33 130 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1141 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    23 2 33 40 2 25 8 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1162 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 23 17 40 2 19 20 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2213 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 23 2 17 130 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2234 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_1019_0219 :
    rowColumnCheck integerGrams directData pair1019 219 = true :=
  row_decoded_column integerGrams directData pair1019 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1019 pair0219 17 33 3 24 0 0 0 0 0 pair_query1019.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1019 pair0219 1019 219 170 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 3 24 33 138 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 3 33 32 1 31 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 24 17 32 1 13 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1625
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 3 17 138 2 27 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2235 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1019_0408 :
    rowColumnCheck integerGrams directData pair1019 408 = true :=
  row_decoded_column integerGrams directData pair1019 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0408 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1019 pair0408 17 33 6 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1019.permutations
    pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData pair1019 pair0408 1019 408 170 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1019
    pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 27 33 134 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1145 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    27 6 33 44 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1166 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 27 17 44 3 10 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2217
    ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 6 17 134 3 16 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2238 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1019_0643 :
    rowColumnCheck integerGrams directData pair1019 643 = true :=
  row_decoded_column integerGrams directData pair1019 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0643 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1019 pair0643 17 33 10 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1019.permutations
    pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData pair1019 pair0643 1019 643 170 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1019
    pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 28 33 198 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1149 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    28 10 33 108 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1167 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 28 17 108 3 10 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2221
    ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 10 17 198 3 16 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2239 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1019_0862 :
    rowColumnCheck integerGrams directData pair1019 862 = true :=
  row_decoded_column integerGrams directData pair1019 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0862 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1019 pair0862 17 33 14 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1019.permutations
    pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData pair1019 pair0862 1019 862 170 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1019
    pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 29 33 194 3 10 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1153 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    29 14 33 104 3 16 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1168 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 29 17 104 3 10 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2225
    ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 14 17 194 3 16 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2240 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1019_0968 :
    rowColumnCheck integerGrams directData pair1019 968 = true :=
  row_decoded_column integerGrams directData pair1019 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1019 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1019 pair0968 17 33 16 32 0 0 0 0 0 pair_query1019.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1019 pair0968 1019 968 170 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1019 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 16 32 33 8 1 14 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 32 16 33 162 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 32 17 162 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query2161 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 16 17 8 1 36 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
