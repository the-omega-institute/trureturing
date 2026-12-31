/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch004.coefficient_1636_1364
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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

theorem coefficient_1636_1364 :
    rowColumnCheck integerGrams directData pair1636 1364 = true :=
  row_decoded_column integerGrams directData pair1636 pair1364 1364 pair_query1364.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1636 pair1364 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1636
    pair1364 31 55 24 56 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1636.permutations pair_query1364.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1636 pair1364 1636 1364 27 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1636 pair_query1364 holo_map027
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 56 55 2 1 31 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2101 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56
    24 55 25 2 7 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2133 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 56 31 25 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3709
    ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 24 31 2 1 28 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3741 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1141 (by decide +kernel) )) scalar036_01)

theorem coefficient_1636_1636 :
    rowColumnCheck integerGrams directData pair1636 1636 = true :=
  row_decoded_column integerGrams directData pair1636 pair1636 1636 pair_query1636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1636 pair1636 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1636
    pair1636 31 55 31 55 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1636.permutations pair_query1636.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1636 pair1636 1636 1636 27 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1636 pair_query1636 holo_map027
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 55 55 0 0 31 55 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 55
    31 55 27 3 6 6 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2132 ordered_query2132 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 31 55 31 27 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3716
    ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 31 31 0 0 55 31 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3740 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3716 (by decide +kernel) )) scalar056_13)

theorem coefficient_1636_1869 :
    rowColumnCheck integerGrams directData pair1636 1869 = true :=
  row_decoded_column integerGrams directData pair1636 pair1869 1869 pair_query1869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1636 pair1869 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1636
    pair1869 31 55 38 64 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1636.permutations pair_query1869.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1636 pair1869 1636 1869 27 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1636 pair_query1869 holo_map027
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 38 64 55 33 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2115 ordered_query4343 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 64
    38 55 58 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2141 ordered_query2601 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 38 64 31 58 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3723 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 64 38 31 33 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3749 ordered_query2577 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_1636_2016 :
    rowColumnCheck integerGrams directData pair1636 2016 = true :=
  row_decoded_column integerGrams directData pair1636 pair2016 2016 pair_query2016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1636 pair2016 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1636 pair2016 31 55 44 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1636.permutations
    pair_query2016.permutations (row_hnum_of_cached_queries integerGrams directData pair1636 pair2016 1636 2016 27 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1636
    pair_query2016 holo_map027 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 44 58 55 43 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2121 ordered_query3941 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    58 44 55 48 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2135 ordered_query3003 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 44 58 31 48 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3729 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 58 44 31 43 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3743 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_1637_0048 :
    rowColumnCheck integerGrams directData pair1637 48 = true :=
  row_decoded_column integerGrams directData pair1637 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0048 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1637 pair0048 31 56 0 48 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1637.permutations
    pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair0048 1637 48 25 2 7 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 48 56 40 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 48 0 56 49 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2125 ordered_query0056 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 48 31 49 2 17 11 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3752 ordered_query3247 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 48 0 31 40 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3800 ordered_query0031
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_1637_0113 :
    rowColumnCheck integerGrams directData pair1637 113 = true :=
  row_decoded_column integerGrams directData pair1637 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0113 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1637 pair0113 31 56 1 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1637.permutations
    pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair0113 1637 113 25 2 7 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 47 56 32 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2078 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 47 1 56 57 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2124 ordered_query0123 First066Data.first066_mixed_map057
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 47 31 57 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3753 ordered_query3180 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 47 1 31 32 1 18 1 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3799 ordered_query0098 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721 (by decide +kernel) )) scalar063_03)

theorem coefficient_1637_0181 :
    rowColumnCheck integerGrams directData pair1637 181 = true :=
  row_decoded_column integerGrams directData pair1637 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637 pair0181 31 56 2 50 0 0 0 0 0 pair_query1637.permutations pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1637 pair0181 1637 181 25 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2
    50 56 160 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 50 2 56 185 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2127 ordered_query0190 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 50 31 185 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3754 ordered_query3381
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 2 31 160 2 15 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3802 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1637_0244 :
    rowColumnCheck integerGrams directData pair1637 244 = true :=
  row_decoded_column integerGrams directData pair1637 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637 pair0244 31 56 3 49 0 0 0 0 0 pair_query1637.permutations pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1637 pair0244 1637 244 25 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3
    49 56 168 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 49 3 56 177 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2126 ordered_query0257 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 49 31 177 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3755 ordered_query3314
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49 3 31 168 2 15 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3801 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_1637_0371 :
    rowColumnCheck integerGrams directData pair1637 371 = true :=
  row_decoded_column integerGrams directData pair1637 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0371 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1637 pair0371 31 56 5 51 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1637.permutations
    pair_query0371.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair0371 1637 371 25 2 7 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query0371 holo_map025 holo_dim2 holo_nums2 entry_holo2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 51 56 36 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 51 5 56 61 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2128 ordered_query0391 mixed_map061 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 5 51 31 61 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3757 ordered_query3448 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    51 5 31 36 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3803 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_1637_0610 :
    rowColumnCheck integerGrams directData pair1637 610 = true :=
  row_decoded_column integerGrams directData pair1637 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0610 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1637 pair0610 31 56 9 52 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1637.permutations
    pair_query0610.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair0610 1637 610 25 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query0610 holo_map025 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 52 56 100 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 52 9 56 125 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2129 ordered_query0659 mixed_map125 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 9 52 31 125 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3761 ordered_query3515 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    52 9 31 100 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3804 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_1637_0833 :
    rowColumnCheck integerGrams directData pair1637 833 = true :=
  row_decoded_column integerGrams directData pair1637 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair0833 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1637 pair0833 31 56 13 53 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1637.permutations
    pair_query0833.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair0833 1637 833 25 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query0833 holo_map025 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 53 56 96 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 53 13 56 121 4 1 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2130 ordered_query0927 mixed_map121 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 13 53 31 121 4 5 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3765 ordered_query3582 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    53 13 31 96 2 15 2 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3805 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0422 (by decide +kernel) )) scalar063_05)

theorem coefficient_1637_1040 :
    rowColumnCheck integerGrams directData pair1637 1040 = true :=
  row_decoded_column integerGrams directData pair1637 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1040 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1637 pair1040 31 56 17 54 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1637.permutations
    pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair1040 1637 1040 25 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 54 56 34 1 31 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2094 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 54 17 56 59 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2131 ordered_query1195 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 17 54 31 59 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3769 ordered_query3649 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 54 17 31 34 1 38 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3806 ordered_query1170
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_1637_1363 :
    rowColumnCheck integerGrams directData pair1637 1363 = true :=
  row_decoded_column integerGrams directData pair1637 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1363 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1637 pair1363 31 56 24 55 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1637.permutations
    pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair1363 1637 1363 25 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 55 56 2 1 31 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 55 24 56 27 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2132 ordered_query1664 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 24 55 31 27 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3776 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    55 24 31 2 1 38 21 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3807 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_1637_1637 :
    rowColumnCheck integerGrams directData pair1637 1637 = true :=
  row_decoded_column integerGrams directData pair1637 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1637 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637
    pair1637 31 56 31 56 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1637.permutations pair_query1637.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1637 pair1637 1637 1637 25 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query1637 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 56 56 0 0 31 56 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56
    31 56 25 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2133 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 56 31 25 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3783
    ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 31 31 0 0 56 31 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3808 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3783 (by decide +kernel) )) scalar063_06)

theorem coefficient_1637_1834 :
    rowColumnCheck integerGrams directData pair1637 1834 = true :=
  row_decoded_column integerGrams directData pair1637 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1834 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637 pair1834 31 56 37 58 0 0 0 0 0 pair_query1637.permutations pair_query1834.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1637 pair1834 1637 1834 25 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query1834 holo_map025 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 37 58 56 41 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query3942 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 58 37 56 48 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2535 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 37 58 31 48 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3789 ordered_query3917
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 58 37 31 41 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3810 ordered_query2510 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1637_1862 :
    rowColumnCheck integerGrams directData pair1637 1862 = true :=
  row_decoded_column integerGrams directData pair1637 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637 pair1862 31 56 38 57 0 0 0 0 0 pair_query1637.permutations pair_query1862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1637 pair1862 1637 1862 25 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query1862 holo_map025 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 38 57 56 33 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2115 ordered_query3875 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 38 56 56 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query2602 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 38 57 31 56 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3790 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 57 38 31 33 2 21 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3809 ordered_query2577 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_1637_1893 :
    rowColumnCheck integerGrams directData pair1637 1893 = true :=
  row_decoded_column integerGrams directData pair1637 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1893 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1637
    pair1893 31 56 39 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1637.permutations pair_query1893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1637 pair1893 1637 1893 25 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1637 pair_query1893 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 60 56 161 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2116 ordered_query4076 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60
    39 56 184 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2137 ordered_query2669 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 39 60 31 184 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query3791 ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 60 39 31 161 3 15 9 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3812 ordered_query2644 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_1637_1919 :
    rowColumnCheck integerGrams directData pair1637 1919 = true :=
  row_decoded_column integerGrams directData pair1637 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1637 pair1919 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1637 pair1919 31 56 40 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1637.permutations
    pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData pair1637 pair1919 1637 1919 25 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1637
    pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 59 56 169 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2117 ordered_query4009 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 59 40 56 176 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2136 ordered_query2736 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 40 59 31 176 3 15 9 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3792 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 59 40 31 169 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3811 ordered_query2711
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_1638_0132 :
    rowColumnCheck integerGrams directData pair1638 132 = true :=
  row_decoded_column integerGrams directData pair1638 pair0132 132 pair_query0132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair0132 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638
    pair0132 31 57 1 66 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1638.permutations pair_query0132.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1638 pair0132 1638 132 56 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1638 pair_query0132 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 66 57 32 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query2078 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    1 57 24 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 66 31 24 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query3820 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 66
    1 31 32 1 9 1 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3885 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0361 (by decide +kernel) )) scalar036_02)

theorem coefficient_1638_1051 :
    rowColumnCheck integerGrams directData pair1638 1051 = true :=
  row_decoded_column integerGrams directData pair1638 pair1051 1051 pair_query1051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair1051 31 57 17 65 0 0 0 0 0 pair_query1638.permutations pair_query1051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair1051 1638 1051 56 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1051 holo_map056 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    17 65 57 34 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 31 65 17 57 26 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2142 ordered_query1196 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 17 65 31 26 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3836 ordered_query4386
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 17 31 34 1 9 21 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_1638_1372 :
    rowColumnCheck integerGrams directData pair1638 1372 = true :=
  row_decoded_column integerGrams directData pair1638 pair1372 1372 pair_query1372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1372 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair1372 31 57 24 64 0 0 0 0 0 pair_query1638.permutations pair_query1372.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair1372 1638 1372 56 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1372 holo_map056 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    24 64 57 2 1 31 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 64 24 57 58 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2141 ordered_query1665 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 24 64 31 58 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3843 ordered_query4319
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 64 24 31 2 1 9 21 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3883 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_1638_1603 :
    rowColumnCheck integerGrams directData pair1638 1603 = true :=
  row_decoded_column integerGrams directData pair1638 pair1603 1603 pair_query1603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1603 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638
    pair1603 31 57 30 58 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1638.permutations pair_query1603.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1638 pair1603 1638 1603 56 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1603 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 58 57 8 1 16 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query2107 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58 30 57 48 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 30 58 31 48 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3849
    ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 30 31 8 1 9 6 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3877 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0366
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1638_1638 :
    rowColumnCheck integerGrams directData pair1638 1638 = true :=
  row_decoded_column integerGrams directData pair1638 pair1638 1638 pair_query1638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1638 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1638 pair1638 31 57 31 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1638.permutations
    pair_query1638.permutations (row_hnum_of_cached_queries integerGrams directData pair1638 pair1638 1638 1638 56 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1638
    pair_query1638 holo_map056 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 57 57 0 0 31 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2108 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2134 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 57 31 57 56 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query2134 ordered_query2134 First066Data.first066_mixed_map056
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 31 57 31 56 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query3850 ordered_query3850 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 57 31 31 0 0 57 31 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query2108
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3850 (by decide +kernel) )) scalar036_03)

theorem coefficient_1638_1676 :
    rowColumnCheck integerGrams directData pair1638 1676 = true :=
  row_decoded_column integerGrams directData pair1638 pair1676 1676 pair_query1676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1676 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair1676 31 57 32 60 0 0 0 0 0 pair_query1638.permutations pair_query1676.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair1676 1638 1676 56 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1676 holo_map056 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32
    60 57 128 1 36 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1459 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 60 32 57 184 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2137 ordered_query2201 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 32 60 31 184 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3851 ordered_query4051
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 32 31 128 1 9 26 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3879 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0386 (by decide +kernel) )) scalar065_10)

theorem coefficient_1638_1709 :
    rowColumnCheck integerGrams directData pair1638 1709 = true :=
  row_decoded_column integerGrams directData pair1638 pair1709 1709 pair_query1709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair1709 31 57 33 59 0 0 0 0 0 pair_query1638.permutations pair_query1709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair1709 1638 1709 56 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1709 holo_map056 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33
    59 57 136 1 26 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1059 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 59 33 57 176 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2136 ordered_query2268 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33 59 31 176 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3852 ordered_query3984
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 33 31 136 1 9 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3878 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0396 (by decide +kernel) )) scalar065_10)

theorem coefficient_1638_1861 :
    rowColumnCheck integerGrams directData pair1638 1861 = true :=
  row_decoded_column integerGrams directData pair1638 pair1861 1861 pair_query1861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair1861 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair1861 31 57 38 56 0 0 0 0 0 pair_query1638.permutations pair_query1861.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair1861 1638 1861 56 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query1861 holo_map056 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    38 56 57 33 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2115 ordered_query3809 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 56 38 57 25 2 7 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2133 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 56 31 25 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 56 38 31 33 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3875 ordered_query2577
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_1638_2049 :
    rowColumnCheck integerGrams directData pair1638 2049 = true :=
  row_decoded_column integerGrams directData pair1638 pair2049 2049 pair_query2049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1638 pair2049 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1638 pair2049 31 57 46 48 0 0 0 0 0 pair_query1638.permutations pair_query2049.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1638 pair2049 1638 2049 56 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1638 pair_query2049 holo_map056 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    46 48 57 9 2 7 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2123 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 48 46 57 49 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2125 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 48 31 49 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3865 ordered_query3247
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 46 31 9 2 24 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3867 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )) scalar065_10)

theorem coefficient_1639_0066 :
    rowColumnCheck integerGrams directData pair1639 66 = true :=
  row_decoded_column integerGrams directData pair1639 pair0066 66 pair_query0066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair0066 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1639 pair0066 31 58 0 66 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1639.permutations
    pair_query0066.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair0066 1639 66 48 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query0066 holo_map048 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 66 58 40 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 66 0 58 24 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2143 ordered_query0058 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 66 31 24 2 17 16 28 1 1 (-3077298693035345688689974194)
    (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3886 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 66 0 31 40 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3952 ordered_query0031
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_1639_1001 :
    rowColumnCheck integerGrams directData pair1639 1001 = true :=
  row_decoded_column integerGrams directData pair1639 pair1001 1001 pair_query1001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639 pair1001 31 58 16 65 0 0 0 0 0 pair_query1639.permutations pair_query1001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1639 pair1001 1639 1001 48 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1001 holo_map048 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    16 65 58 42 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 65 16 58 26 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2142 ordered_query1130 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 16 65 31 26 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3902 ordered_query4386
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 16 31 42 2 7 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3951 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1639_1329 :
    rowColumnCheck integerGrams directData pair1639 1329 = true :=
  row_decoded_column integerGrams directData pair1639 pair1329 1329 pair_query1329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639 pair1329 31 58 23 64 0 0 0 0 0 pair_query1639.permutations pair_query1329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1639 pair1329 1639 1329 48 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1329 holo_map048 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    23 64 58 10 2 25 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 64 23 58 58 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2141 ordered_query1599 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 23 64 31 58 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3909 ordered_query4319
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 23 31 10 2 7 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3950 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1639_1602 :
    rowColumnCheck integerGrams directData pair1639 1602 = true :=
  row_decoded_column integerGrams directData pair1639 pair1602 1602 pair_query1602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1602 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1639 pair1602 31 58 30 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1639.permutations
    pair_query1602.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1602 1639 1602 48 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1602 holo_map048 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 57 58 8 1 16 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2107 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    57 30 58 56 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2134 ordered_query2068 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 30 57 31 56 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3916 ordered_query3850 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 57 30 31 8 1 19 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3943 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0766 (by decide +kernel) )) scalar063_03)

theorem coefficient_1639_1639 :
    rowColumnCheck integerGrams directData pair1639 1639 = true :=
  row_decoded_column integerGrams directData pair1639 pair1639 1639 pair_query1639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1639 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639
    pair1639 31 58 31 58 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1639.permutations pair_query1639.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1639 pair1639 1639 1639 48 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1639 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 58 58 0 0 31 58 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58
    31 58 48 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2135 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 31 58 31 48 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3917 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 58 31 31 0 0 58 31 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3944 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3917 (by decide +kernel) )) scalar063_06)

theorem coefficient_1639_1675 :
    rowColumnCheck integerGrams directData pair1639 1675 = true :=
  row_decoded_column integerGrams directData pair1639 pair1675 1675 pair_query1675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1675 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1639 pair1675 31 58 32 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1639.permutations
    pair_query1675.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1675 1639 1675 48 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1675 holo_map048 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 59 58 128 1 36 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2109 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 59 32 58 176 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2136 ordered_query2202
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 32 59 31 176 3 10 9 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3918 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 32 31 128 1 39 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3945 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1586 (by decide +kernel) )) scalar063_00)

theorem coefficient_1639_1710 :
    rowColumnCheck integerGrams directData pair1639 1710 = true :=
  row_decoded_column integerGrams directData pair1639 pair1710 1710 pair_query1710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1710 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1639 pair1710 31 58 33 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1639.permutations
    pair_query1710.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1710 1639 1710 48 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1710 holo_map048 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 60 58 136 1 26 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2110 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 60 33 58 184 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2137 ordered_query2269
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 33 60 31 184 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3919 ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 33 31 136 1 29 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3946 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1196 (by decide +kernel) )) scalar063_00)

theorem coefficient_1639_1744 :
    rowColumnCheck integerGrams directData pair1639 1744 = true :=
  row_decoded_column integerGrams directData pair1639 pair1744 1744 pair_query1744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1744 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1639 pair1744 31 58 34 61 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1639.permutations
    pair_query1744.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1744 1639 1744 48 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1744 holo_map048 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 61 58 12 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2111 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    61 34 58 60 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2138 ordered_query2336 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 34 61 31 60 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3920 ordered_query4118 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 61 34 31 12 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3947 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1639_1777 :
    rowColumnCheck integerGrams directData pair1639 1777 = true :=
  row_decoded_column integerGrams directData pair1639 pair1777 1777 pair_query1777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1777 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1639 pair1777 31 58 35 62 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1639.permutations
    pair_query1777.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1777 1639 1777 48 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1777 holo_map048 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 62 58 76 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2112 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    62 35 58 124 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2139 ordered_query2403 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 35 62 31 124 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3921 ordered_query4185 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 62 35 31 76 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3948 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1639_1809 :
    rowColumnCheck integerGrams directData pair1639 1809 = true :=
  row_decoded_column integerGrams directData pair1639 pair1809 1809 pair_query1809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1809 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1639 pair1809 31 58 36 63 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1639.permutations
    pair_query1809.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair1809 1639 1809 48 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query1809 holo_map048 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 63 58 72 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    63 36 58 120 4 1 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2140 ordered_query2470 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 36 63 31 120 4 3 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3922 ordered_query4252 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0022 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 63 36 31 72 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3949 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_1639_1832 :
    rowColumnCheck integerGrams directData pair1639 1832 = true :=
  row_decoded_column integerGrams directData pair1639 pair1832 1832 pair_query1832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair1832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639 pair1832 31 58 37 56 0 0 0 0 0 pair_query1639.permutations pair_query1832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1639 pair1832 1639 1832 48 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query1832 holo_map048 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 37 56 58 41 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2114 ordered_query3810 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 56 37 58 25 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2133 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 56 31 25 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3923 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 56 37 31 41 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3942 ordered_query2510
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_1639_2013 :
    rowColumnCheck integerGrams directData pair1639 2013 = true :=
  row_decoded_column integerGrams directData pair1639 pair2013 2013 pair_query2013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair2013 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1639 pair2013 31 58 44 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1639.permutations
    pair_query2013.permutations (row_hnum_of_cached_queries integerGrams directData pair1639 pair2013 1639 2013 48 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1639
    pair_query2013 holo_map048 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 44 55 58 43 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2121 ordered_query3743 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    55 44 58 27 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2132 ordered_query3006 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 44 55 31 27 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3930
    ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 55 44 31 43 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3941 ordered_query2979 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1639_2034 :
    rowColumnCheck integerGrams directData pair1639 2034 = true :=
  row_decoded_column integerGrams directData pair1639 pair2034 2034 pair_query2034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair2034 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639
    pair2034 31 58 45 54 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1639.permutations pair_query2034.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1639 pair2034 1639 2034 48 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query2034 holo_map048
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 45 54 58 11 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2122 ordered_query3676 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 54 45 58 59 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2131 ordered_query3073 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 45 54 31 59 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3931 ordered_query3649
    mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 54 45 31 11 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3940 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_1639_2048 :
    rowColumnCheck integerGrams directData pair1639 2048 = true :=
  row_decoded_column integerGrams directData pair1639 pair2048 2048 pair_query2048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1639 pair2048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1639 pair2048 31 58 46 47 0 0 0 0 0 pair_query1639.permutations pair_query2048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1639 pair2048 1639 2048 48 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1639 pair_query2048 holo_map048 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    31 46 47 58 9 2 7 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2123 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 47 46 58 57 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2124 ordered_query3140 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 46 47 31 57 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3932 ordered_query3180
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 46 31 9 2 25 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3933 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )) scalar065_10)

theorem coefficient_1640_0261 :
    rowColumnCheck integerGrams directData pair1640 261 = true :=
  row_decoded_column integerGrams directData pair1640 pair0261 261 pair_query0261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair0261 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640 pair0261 31 59 3 66 0 0 0 0 0 pair_query1640.permutations pair_query0261.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1640 pair0261 1640 261 176 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1640 pair_query0261 holo_map176 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    3 66 59 168 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 31 66 3 59 24 2 7 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0260 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 66 31 24 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3956 ordered_query4453
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 66 3 31 168 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4019 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1640_1148 :
    rowColumnCheck integerGrams directData pair1640 1148 = true :=
  row_decoded_column integerGrams directData pair1640 pair1148 1148 pair_query1148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1148 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640
    pair1148 31 59 19 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1640.permutations pair_query1148.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1640 pair1148 1640 1148 176 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1640 pair_query1148
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 65 59 170 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2096 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    65 19 59 26 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2142 ordered_query1332 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 19 65 31 26 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3972 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 65 19 31 170 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4018 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_06)

theorem coefficient_1640_1455 :
    rowColumnCheck integerGrams directData pair1640 1455 = true :=
  row_decoded_column integerGrams directData pair1640 pair1455 1455 pair_query1455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1455 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1640 pair1455 31 59 26 64 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1640.permutations
    pair_query1455.permutations (row_hnum_of_cached_queries integerGrams directData pair1640 pair1455 1640 1455 176 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1640
    pair_query1455 holo_map176 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 64 59 138 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2103 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    64 26 59 58 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2141 ordered_query1801 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 26 64 31 58 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3979 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 64 26 31 138 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4017 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_02)

theorem coefficient_1640_1605 :
    rowColumnCheck integerGrams directData pair1640 1605 = true :=
  row_decoded_column integerGrams directData pair1640 pair1605 1605 pair_query1605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640 pair1605 31 59 30 60 0 0 0 0 0 pair_query1640.permutations pair_query1605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1640 pair1605 1640 1605 176 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1640 pair_query1605 holo_map176 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    30 60 59 8 1 16 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 60 30 59 184 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2137 ordered_query2069 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 30 60 31 184 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3983 ordered_query4051
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 30 31 8 1 29 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4013 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1166 (by decide +kernel) )) scalar065_10)

theorem coefficient_1640_1640 :
    rowColumnCheck integerGrams directData pair1640 1640 = true :=
  row_decoded_column integerGrams directData pair1640 pair1640 1640 pair_query1640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1640 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640
    pair1640 31 59 31 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1640.permutations pair_query1640.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1640 pair1640 1640 1640 176 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1640 pair_query1640 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 59 59 0 0 31 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 59
    31 59 176 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2136 ordered_query2136 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 31 59 31 176 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3984 ordered_query3984 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 59 31 31 0 0 59 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3984 (by decide +kernel) )) scalar056_13)

theorem coefficient_1640_1674 :
    rowColumnCheck integerGrams directData pair1640 1674 = true :=
  row_decoded_column integerGrams directData pair1640 pair1674 1674 pair_query1674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1674 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640
    pair1674 31 59 32 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1640.permutations pair_query1674.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1640 pair1674 1640 1674 176 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1640 pair_query1674
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 58 59 128 1 36 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2109 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    58 32 59 48 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2203 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 32 58 31 48 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3985 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 58 32 31 128 1 29 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4011 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1186 (by decide +kernel) )) scalar036_01)

theorem coefficient_1640_1707 :
    rowColumnCheck integerGrams directData pair1640 1707 = true :=
  row_decoded_column integerGrams directData pair1640 pair1707 1707 pair_query1707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1707 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640 pair1707 31 59 33 57 0 0 0 0 0 pair_query1640.permutations pair_query1707.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1640 pair1707 1640 1707 176 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1640 pair_query1707 holo_map176 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    33 57 59 136 1 26 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 33 59 56 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query2270 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 33 57 31 56 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3986 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 33 31 136 1 19 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4010 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0796 (by decide +kernel) )) scalar065_10)

theorem coefficient_1640_1916 :
    rowColumnCheck integerGrams directData pair1640 1916 = true :=
  row_decoded_column integerGrams directData pair1640 pair1916 1916 pair_query1916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair1916 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1640 pair1916 31 59 40 56 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1640.permutations
    pair_query1916.permutations (row_hnum_of_cached_queries integerGrams directData pair1640 pair1916 1640 1916 176 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1640
    pair_query1916 holo_map176 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 56 59 169 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2117 ordered_query3811 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 56 40 59 25 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2133 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 40 56 31 25 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3993 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    56 40 31 169 3 16 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4009 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) )) scalar056_01)

theorem coefficient_1640_2051 :
    rowColumnCheck integerGrams directData pair1640 2051 = true :=
  row_decoded_column integerGrams directData pair1640 pair2051 2051 pair_query2051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1640 pair2051 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1640
    pair2051 31 59 46 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1640.permutations pair_query2051.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1640 pair2051 1640 2051 176 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1640 pair_query2051
    holo_map176 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 50 59 9 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2123 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 50 46 59 185 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2127 ordered_query3141 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 46 50 31 185 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3999
    ordered_query3381 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 46 31 9 2 26 16 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4003 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1641_0197 :
    rowColumnCheck integerGrams directData pair1641 197 = true :=
  row_decoded_column integerGrams directData pair1641 pair0197 197 pair_query0197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair0197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641 pair0197 31 60 2 66 0 0 0 0 0 pair_query1641.permutations pair_query0197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1641 pair0197 1641 197 184 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1641 pair_query0197 holo_map184 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    2 66 60 160 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 31 66 2 60 24 2 7 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0194 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 2 66 31 24 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4022 ordered_query4453
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 66 2 31 160 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4086 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_1641_1100 :
    rowColumnCheck integerGrams directData pair1641 1100 = true :=
  row_decoded_column integerGrams directData pair1641 pair1100 1100 pair_query1100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1100 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1641 pair1100 31 60 18 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1641.permutations
    pair_query1100.permutations (row_hnum_of_cached_queries integerGrams directData pair1641 pair1100 1641 1100 184 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1641
    pair_query1100 holo_map184 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 65 60 162 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2095 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    65 18 60 26 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2142 ordered_query1266 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 18 65 31 26 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4038 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 65 18 31 162 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4085 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_02)

theorem coefficient_1641_1414 :
    rowColumnCheck integerGrams directData pair1641 1414 = true :=
  row_decoded_column integerGrams directData pair1641 pair1414 1414 pair_query1414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1414 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641
    pair1414 31 60 25 64 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1641.permutations pair_query1414.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1641 pair1414 1641 1414 184 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1414
    holo_map184 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 64 60 130 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2102 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    64 25 60 58 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2141 ordered_query1735 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 25 64 31 58 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4045 ordered_query4319 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 64 25 31 130 2 7 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4084 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_06)

theorem coefficient_1641_1604 :
    rowColumnCheck integerGrams directData pair1641 1604 = true :=
  row_decoded_column integerGrams directData pair1641 pair1604 1604 pair_query1604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1604 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641 pair1604 31 60 30 59 0 0 0 0 0 pair_query1641.permutations pair_query1604.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1641 pair1604 1641 1604 184 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1604 holo_map184 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    30 59 60 8 1 16 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0669 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 59 30 60 176 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2136 ordered_query2070 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 30 59 31 176 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4050 ordered_query3984
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 30 31 8 1 39 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4079 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1566 (by decide +kernel) )) scalar065_10)

theorem coefficient_1641_1641 :
    rowColumnCheck integerGrams directData pair1641 1641 = true :=
  row_decoded_column integerGrams directData pair1641 pair1641 1641 pair_query1641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1641 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641
    pair1641 31 60 31 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1641.permutations pair_query1641.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1641 pair1641 1641 1641 184 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1641 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 60 60 0 0 31 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60
    31 60 184 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2137 ordered_query2137 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 31 60 31 184 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4051 ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 60 31 31 0 0 60 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4051 (by decide +kernel) )) scalar056_13)

theorem coefficient_1641_1673 :
    rowColumnCheck integerGrams directData pair1641 1673 = true :=
  row_decoded_column integerGrams directData pair1641 pair1673 1673 pair_query1673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1673 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641 pair1673 31 60 32 57 0 0 0 0 0 pair_query1641.permutations pair_query1673.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1641 pair1673 1641 1673 184 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1673 holo_map184 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    32 57 60 128 1 36 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1449 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 57 32 60 56 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2134 ordered_query2204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 32 57 31 56 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4052 ordered_query3850
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 32 31 128 1 19 26 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4077 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0786 (by decide +kernel) )) scalar065_10)

theorem coefficient_1641_1708 :
    rowColumnCheck integerGrams directData pair1641 1708 = true :=
  row_decoded_column integerGrams directData pair1641 pair1708 1708 pair_query1708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1708 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641
    pair1708 31 60 33 58 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1641.permutations pair_query1708.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1641 pair1708 1641 1708 184 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1708
    holo_map184 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 58 60 136 1 26 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2110 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    58 33 60 48 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2271 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 33 58 31 48 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4053 ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 58 33 31 136 1 39 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4078 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1596 (by decide +kernel) )) scalar036_01)

theorem coefficient_1641_1889 :
    rowColumnCheck integerGrams directData pair1641 1889 = true :=
  row_decoded_column integerGrams directData pair1641 pair1889 1889 pair_query1889.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair1889 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1641
    pair1889 31 60 39 56 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1641.permutations pair_query1889.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1641 pair1889 1641 1889 184 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1641 pair_query1889
    holo_map184 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 39 56 60 161 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2116 ordered_query3812 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 56 39 60 25 2 7 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2133 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 56 31 25 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query4059 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    56 39 31 161 3 16 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4076 ordered_query2644 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) )) scalar056_05)

theorem coefficient_1641_2050 :
    rowColumnCheck integerGrams directData pair1641 2050 = true :=
  row_decoded_column integerGrams directData pair1641 pair2050 2050 pair_query2050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1641 pair2050 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1641 pair2050 31 60 46 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1641.permutations
    pair_query2050.permutations (row_hnum_of_cached_queries integerGrams directData pair1641 pair2050 1641 2050 184 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1641
    pair_query2050 holo_map184 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 49 60 9 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2123 ordered_query3343 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    49 46 60 177 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2126 ordered_query3142 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 46 49 31 177 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4066 ordered_query3314 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 49 46 31 9 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4069 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) )) scalar056_02)

theorem coefficient_1642_0386 :
    rowColumnCheck integerGrams directData pair1642 386 = true :=
  row_decoded_column integerGrams directData pair1642 pair0386 386 pair_query0386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1642 pair0386 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1642
    pair0386 31 61 5 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1642.permutations pair_query0386.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1642 pair0386 1642 386 60 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1642 pair_query0386 holo_map060
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 66 61 36 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2082 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    5 61 24 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0396 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 5 66 31 24 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4092 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 66 5 31 36 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4153 ordered_query0366 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) )) scalar036_00)

theorem coefficient_1642_1642 :
    rowColumnCheck integerGrams directData pair1642 1642 = true :=
  row_decoded_column integerGrams directData pair1642 pair1642 1642 pair_query1642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1642 pair1642 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1642
    pair1642 31 61 31 61 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1642.permutations pair_query1642.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1642 pair1642 1642 1642 60 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1642 pair_query1642 holo_map060
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 61 61 0 0 31 61 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 61
    31 61 60 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2138 ordered_query2138 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 31 61 31 60 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4118 ordered_query4118 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 31 31 0 0 61 31 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4148 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4118 (by decide +kernel) )) scalar036_04)

theorem coefficient_1642_1741 :
    rowColumnCheck integerGrams directData pair1642 1741 = true :=
  row_decoded_column integerGrams directData pair1642 pair1741 1741 pair_query1741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1642 pair1741 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1642
    pair1741 31 61 34 58 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1642.permutations pair_query1741.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1642 pair1741 1642 1741 60 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1642 pair_query1741 holo_map060
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 58 61 12 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2111 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58 34 61 48 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2339 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 34 58 31 48 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4121
    ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 34 31 12 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4145 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1643_0624 :
    rowColumnCheck integerGrams directData pair1643 624 = true :=
  row_decoded_column integerGrams directData pair1643 pair0624 624 pair_query0624.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1643 pair0624 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1643
    pair0624 31 62 9 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1643.permutations pair_query0624.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1643 pair0624 1643 624 124 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1643 pair_query0624 holo_map124
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 66 62 100 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2086 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    9 62 24 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 66 31 24 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4163 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 66 9 31 100 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4220 ordered_query0634 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) )) scalar036_00)

theorem coefficient_1643_1643 :
    rowColumnCheck integerGrams directData pair1643 1643 = true :=
  row_decoded_column integerGrams directData pair1643 pair1643 1643 pair_query1643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1643 pair1643 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1643
    pair1643 31 62 31 62 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1643.permutations pair_query1643.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1643 pair1643 1643 1643 124 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1643 pair_query1643 holo_map124
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 62 62 0 0 31 62 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 62
    31 62 124 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2139 ordered_query2139 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 31 62 31 124 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4185 ordered_query4185 First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 31 31 0 0 62 31 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4216 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4185 (by decide +kernel) )) scalar036_04)

theorem coefficient_1643_1773 :
    rowColumnCheck integerGrams directData pair1643 1773 = true :=
  row_decoded_column integerGrams directData pair1643 pair1773 1773 pair_query1773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1643 pair1773 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1643
    pair1773 31 62 35 58 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1643.permutations pair_query1773.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1643 pair1773 1643 1773 124 4 1 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1643 pair_query1773 holo_map124
    holo_dim4 holo_nums4 entry_holo4_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 58 62 76 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2112 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 58 35 62 48 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2135 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 58 31 48 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4189
    ordered_query3917 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 35 31 76 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4212 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1644_0846 :
    rowColumnCheck integerGrams directData pair1644 846 = true :=
  row_decoded_column integerGrams directData pair1644 pair0846 846 pair_query0846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1644 pair0846 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1644
    pair0846 31 63 13 66 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1644.permutations pair_query0846.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1644 pair0846 1644 846 120 4 1 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1644 pair_query0846 holo_map120
    holo_dim4 holo_nums4 entry_holo4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 66 63 96 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2090 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66
    13 63 24 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2143 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 66 31 24 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4234 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 66 13 31 96 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4287 ordered_query0902 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198 (by decide +kernel) )) scalar036_00)

theorem coefficient_1644_1644 :
    rowColumnCheck integerGrams directData pair1644 1644 = true :=
  row_decoded_column integerGrams directData pair1644 pair1644 1644 pair_query1644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1644 pair1644 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1644
    pair1644 31 63 31 63 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1644.permutations pair_query1644.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1644 pair1644 1644 1644 120 4 1 1 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1644 pair_query1644 holo_map120
    holo_dim4 holo_nums4 entry_holo4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 63 63 0 0 31 63 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2108 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 63
    31 63 120 4 1 1 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2140 ordered_query2140 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 31 63 31 120 4 4 4 6 1 1 15576839471164381290485760792 15576839471164381290485760792
    IntegerQuarticData.mixed4 ordered_query4252 ordered_query4252 First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0028 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 31 31 0 0 63 31 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4284 ordered_query2108 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4252 (by decide +kernel) )) scalar036_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
