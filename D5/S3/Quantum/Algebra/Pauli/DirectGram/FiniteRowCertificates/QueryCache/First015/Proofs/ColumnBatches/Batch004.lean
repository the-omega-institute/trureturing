/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch004.coefficient_0923_0765
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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

theorem coefficient_0923_0765 :
    rowColumnCheck integerGrams directData pair0923 765 = true :=
  row_decoded_column integerGrams directData pair0923 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0765 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923 pair0765 15 38 12 39 0 0 0 0 0 pair_query0923.permutations pair_query0765.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0923 pair0765 923 765 201 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0765 holo_map201 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 39 38 128 1 13 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 39 12 38 73 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 12 39 15 73 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2558 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 12 15 128 1 37 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1483 (by decide +kernel) )) scalar065_10)

theorem coefficient_0923_0820 :
    rowColumnCheck integerGrams directData pair0923 820 = true :=
  row_decoded_column integerGrams directData pair0923 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0820 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923
    pair0820 15 38 13 40 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0923.permutations pair_query0820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0923 pair0820 923 820 201 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0820
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 40 38 136 1 33 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    40 13 38 65 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1045 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 40 15 65 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2559
    ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 13 15 136 1 27 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1103
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0923_0870 :
    rowColumnCheck integerGrams directData pair0923 870 = true :=
  row_decoded_column integerGrams directData pair0923 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0870 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923 pair0870 15 38 14 37 0 0 0 0 0 pair_query0923.permutations pair_query0870.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0923 pair0870 923 870 201 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0870 holo_map201 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 37 38 8 1 33 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1327 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 37 14 38 193 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query0976 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 37 15 193 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2560 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 14 15 8 1 17 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_0923_0923 :
    rowColumnCheck integerGrams directData pair0923 923 = true :=
  row_decoded_column integerGrams directData pair0923 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0923 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923
    pair0923 15 38 15 38 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0923.permutations pair_query0923.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0923 pair0923 923 923 201 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0923 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 38 38 0 0 15 38 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38
    15 38 201 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1043 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 38 15 201 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2561
    ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 15 15 0 0 38 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2584 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2561 (by decide +kernel) )) scalar056_13)

theorem coefficient_0923_2121 :
    rowColumnCheck integerGrams directData pair0923 2121 = true :=
  row_decoded_column integerGrams directData pair0923 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair2121 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0923 pair2121 15 38 49 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0923.permutations
    pair_query2121.permutations (row_hnum_of_cached_queries integerGrams directData pair0923 pair2121 923 2121 201 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0923
    pair_query2121 holo_map201 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 63 38 89 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1054 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 49 38 144 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1068 ordered_query3321 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 49 63 15 144 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2595 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 63 49 15 89 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2609 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0923_2179 :
    rowColumnCheck integerGrams directData pair0923 2179 = true :=
  row_decoded_column integerGrams directData pair0923 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair2179 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923
    pair2179 15 38 53 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0923.permutations pair_query2179.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0923 pair2179 923 2179 201 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0923 pair_query2179 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 59 38 145 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1058 ordered_query3991 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 53 38 88 3 4 15 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1064 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 59 15 88 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2599 ordered_query3968
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 59 53 15 145 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2605 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0924_0109 :
    rowColumnCheck integerGrams directData pair0924 109 = true :=
  row_decoded_column integerGrams directData pair0924 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924 pair0109 15 39 1 43 0 0 0 0 0 pair_query0924.permutations pair_query0109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0924 pair0109 924 109 73 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0109 holo_map073 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 43
    39 200 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 43 1 39 129 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query0106 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 1 43 15 129 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2614 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 1 15 200 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0924_0362 :
    rowColumnCheck integerGrams directData pair0924 362 = true :=
  row_decoded_column integerGrams directData pair0924 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0362 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0924 pair0362 15 39 5 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0924.permutations
    pair_query0362.permutations (row_hnum_of_cached_queries integerGrams directData pair0924 pair0362 924 362 73 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0924
    pair_query0362 holo_map073 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 42 39 204 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    42 5 39 133 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1047 ordered_query0374 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 42 15 133 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2618
    ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 5 15 204 2 5 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2655 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0924_0599 :
    rowColumnCheck integerGrams directData pair0924 599 = true :=
  row_decoded_column integerGrams directData pair0924 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0599 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924
    pair0599 15 39 9 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0924.permutations pair_query0599.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0924 pair0599 924 599 73 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0599 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 41 39 140 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 9 39 197 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1046 ordered_query0642 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 9 41 15 197 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2622 ordered_query2762
    mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 9 15 140 2 5 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) )) scalar056_06)

theorem coefficient_0924_0764 :
    rowColumnCheck integerGrams directData pair0924 764 = true :=
  row_decoded_column integerGrams directData pair0924 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0764 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924 pair0764 15 39 12 38 0 0 0 0 0 pair_query0924.permutations pair_query0764.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0924 pair0764 924 764 73 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0764 holo_map073 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 38
    39 128 1 13 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0557 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 38 12 39 201 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 38 15 201 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2625 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 12 15 128 1 27 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1083 (by decide +kernel) )) scalar065_10)

theorem coefficient_0924_0817 :
    rowColumnCheck integerGrams directData pair0924 817 = true :=
  row_decoded_column integerGrams directData pair0924 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924 pair0817 15 39 13 37 0 0 0 0 0 pair_query0924.permutations pair_query0817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0924 pair0817 924 817 73 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0817 holo_map073 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 37
    39 136 1 33 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1327 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 37 13 39 193 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query0910 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 13 37 15 193 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2626 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 13 15 136 1 17 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_0924_0873 :
    rowColumnCheck integerGrams directData pair0924 873 = true :=
  row_decoded_column integerGrams directData pair0924 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0873 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924
    pair0873 15 39 14 40 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0924.permutations pair_query0873.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0924 pair0873 924 873 73 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0873 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 40 39 8 1 33 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 14 39 65 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1045 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 40 15 65 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2695 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 14 15 8 1 27 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1103 (by decide +kernel) )) scalar036_01)

theorem coefficient_0924_0924 :
    rowColumnCheck integerGrams directData pair0924 924 = true :=
  row_decoded_column integerGrams directData pair0924 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0924 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924
    pair0924 15 39 15 39 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0924.permutations pair_query0924.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0924 pair0924 924 924 73 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0924 holo_map073 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 39 39 0 0 15 39 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 15 39 73 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1044 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 39 15 73 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2628 ordered_query2628 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 15 15 0 0 39 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2652 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2628 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0924_2103 :
    rowColumnCheck integerGrams directData pair0924 2103 = true :=
  row_decoded_column integerGrams directData pair0924 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair2103 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0924
    pair2103 15 39 48 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0924.permutations pair_query2103.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0924 pair2103 924 2103 73 3 4 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0924 pair_query2103 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 63 39 217 3 4 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1053 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 48 39 144 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3255 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 48 63 15 144 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2661
    ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 48 15 217 3 14 9
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2676 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0924_2178 :
    rowColumnCheck integerGrams directData pair0924 2178 = true :=
  row_decoded_column integerGrams directData pair0924 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair2178 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0924 pair2178 15 39 53 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0924.permutations
    pair_query2178.permutations (row_hnum_of_cached_queries integerGrams directData pair0924 pair2178 924 2178 73 3 4 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0924
    pair_query2178 holo_map073 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 58 39 145 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1058 ordered_query3925 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    58 53 39 216 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1063 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 58 15 216 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2666 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    58 53 15 145 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2671 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0925_0043 :
    rowColumnCheck integerGrams directData pair0925 43 = true :=
  row_decoded_column integerGrams directData pair0925 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0043 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0925 pair0043 15 40 0 43 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0925.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair0043 925 43 65 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 43 40 192 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 0 40 129 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1048 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 43 15 129 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2680
    ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 0 15 192 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2723 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0925_0300 :
    rowColumnCheck integerGrams directData pair0925 300 = true :=
  row_decoded_column integerGrams directData pair0925 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925 pair0300 15 40 4 42 0 0 0 0 0 pair_query0925.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0925 pair0300 925 300 65 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    42 40 196 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 42 4 40 133 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1047 ordered_query0308 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 4 42 15 133 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2684 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 4 15 196 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0925_0541 :
    rowColumnCheck integerGrams directData pair0925 541 = true :=
  row_decoded_column integerGrams directData pair0925 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925 pair0541 15 40 8 41 0 0 0 0 0 pair_query0925.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0925 pair0541 925 541 65 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    41 40 132 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 41 8 40 197 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query0576 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 8 41 15 197 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2688 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 8 15 132 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0925_0763 :
    rowColumnCheck integerGrams directData pair0925 763 = true :=
  row_decoded_column integerGrams directData pair0925 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0763 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0925 pair0763 15 40 12 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0925.permutations
    pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair0763 925 763 65 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 37 40 128 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    37 12 40 193 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1042 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 12 37 15 193 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2692
    ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 12 15 128 1 17 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0683
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0925_0818 :
    rowColumnCheck integerGrams directData pair0925 818 = true :=
  row_decoded_column integerGrams directData pair0925 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0818 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0925 pair0818 15 40 13 38 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0925.permutations
    pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair0818 925 818 65 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 38 40 136 1 33 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 38 13 40 201 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1043 ordered_query0911 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 38 15 201 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2693 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 38 13 15 136 1 37 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2718 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503 (by decide +kernel) )) scalar063_00)

theorem coefficient_0925_0872 :
    rowColumnCheck integerGrams directData pair0925 872 = true :=
  row_decoded_column integerGrams directData pair0925 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0872 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0925 pair0872 15 40 14 39 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0925.permutations
    pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair0872 925 872 65 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 39 40 8 1 33 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    39 14 40 73 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1044 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 14 39 15 73 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2694
    ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 14 15 8 1 37 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2719 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0925_0925 :
    rowColumnCheck integerGrams directData pair0925 925 = true :=
  row_decoded_column integerGrams directData pair0925 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0925 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925
    pair0925 15 40 15 40 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0925.permutations pair_query0925.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0925 pair0925 925 925 65 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0925 holo_map065 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 40 40 0 0 15 40 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 15 40 65 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1045 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 40 15 65 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2695
    mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 15 15 0 0 40 15 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2720 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2695 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0925_1265 :
    rowColumnCheck integerGrams directData pair0925 1265 = true :=
  row_decoded_column integerGrams directData pair0925 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0925 pair1265 15 40 22 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0925.permutations
    pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair1265 925 1265 65 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 44 40 130 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    44 22 40 195 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1049 ordered_query1514 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 22 44 15 195 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2702
    ordered_query2963 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 22 15 130 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2724 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0925_1553 :
    rowColumnCheck integerGrams directData pair0925 1553 = true :=
  row_decoded_column integerGrams directData pair0925 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1553 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0925 pair1553 15 40 29 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0925.permutations
    pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair1553 925 1553 65 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 45 40 162 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1034 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    45 29 40 227 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1050 ordered_query1983 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 29 45 15 227 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2709
    ordered_query3030 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 29 15 162 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2725 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0925_1792 :
    rowColumnCheck integerGrams directData pair0925 1792 = true :=
  row_decoded_column integerGrams directData pair0925 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair1792 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0925 pair1792 15 40 36 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0925.permutations
    pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair1792 925 1792 65 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 46 40 160 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1041 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 46 36 40 225 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1051 ordered_query2452 mixed_map225 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 36 46 15 225 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2716 ordered_query3097 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    46 36 15 160 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2726 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0925_2084 :
    rowColumnCheck integerGrams directData pair0925 2084 = true :=
  row_decoded_column integerGrams directData pair0925 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925 pair2084 15 40 47 63 0 0 0 0 0 pair_query0925.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0925 pair2084 925 2084 65 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 47
    63 40 209 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 47 40 144 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3189 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 47 63 15 144 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2727 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 63 47 15 209 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2743 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0925_2153 :
    rowColumnCheck integerGrams directData pair0925 2153 = true :=
  row_decoded_column integerGrams directData pair0925 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2153 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0925 pair2153 15 40 51 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0925.permutations
    pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData pair0925 pair2153 925 2153 65 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0925
    pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 62 40 213 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1056 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 62 51 40 148 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1067 ordered_query3457 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 51 62 15 148 3 16 12 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2731 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 62 51 15 213 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2742 ordered_query3432 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0925_2167 :
    rowColumnCheck integerGrams directData pair0925 2167 = true :=
  row_decoded_column integerGrams directData pair0925 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2167 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925
    pair2167 15 40 52 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0925.permutations pair_query2167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0925 pair2167 925 2167 65 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2167 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 61 40 149 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1057 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 52 40 212 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1066 ordered_query3524 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 52 61 15 212 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2732 ordered_query4102
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 61 52 15 149 3 14 12 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2741 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0925_2177 :
    rowColumnCheck integerGrams directData pair0925 2177 = true :=
  row_decoded_column integerGrams directData pair0925 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0925 pair2177 15 40 53 57 0 0 0 0 0 pair_query0925.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0925 pair2177 925 2177 65 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0925 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53
    57 40 145 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query3859 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 53 40 208 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query3591 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 53 57 15 208 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2733 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 57 53 15 145 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2737 ordered_query3566
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0926_0237 :
    rowColumnCheck integerGrams directData pair0926 237 = true :=
  row_decoded_column integerGrams directData pair0926 pair0237 237 pair_query0237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926 pair0237 15 41 3 42 0 0 0 0 0 pair_query0926.permutations pair_query0237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0926 pair0237 926 237 197 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0237 holo_map197 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    42 41 64 1 13 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 42 3 41 133 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1047 ordered_query0242 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 3 42 15 133 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2750 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 3 15 64 1 37 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1483 (by decide +kernel) )) scalar065_10)

theorem coefficient_0926_0484 :
    rowColumnCheck integerGrams directData pair0926 484 = true :=
  row_decoded_column integerGrams directData pair0926 pair0484 484 pair_query0484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0484 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926
    pair0484 15 41 7 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0926.permutations pair_query0484.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0926 pair0484 926 484 197 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0484
    holo_map197 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 43 41 68 1 33 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 7 41 129 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1048 ordered_query0510 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 7 43 15 129 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2754
    ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 7 15 68 1 27 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1103
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0926_0540 :
    rowColumnCheck integerGrams directData pair0926 540 = true :=
  row_decoded_column integerGrams directData pair0926 pair0540 540 pair_query0540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0540 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926 pair0540 15 41 8 40 0 0 0 0 0 pair_query0926.permutations pair_query0540.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0926 pair0540 926 540 197 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0540 holo_map197 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    40 41 132 2 25 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 40 8 41 65 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 40 15 65 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 8 15 132 2 14 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0926_0597 :
    rowColumnCheck integerGrams directData pair0926 597 = true :=
  row_decoded_column integerGrams directData pair0926 pair0597 597 pair_query0597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0597 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926
    pair0597 15 41 9 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0926.permutations pair_query0597.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0926 pair0597 926 597 197 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0597
    holo_map197 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 39 41 140 2 27 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    39 9 41 73 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1044 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 39 15 73 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2756
    ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 9 15 140 2 14 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0926_0653 :
    rowColumnCheck integerGrams directData pair0926 653 = true :=
  row_decoded_column integerGrams directData pair0926 pair0653 653 pair_query0653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0653 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0926 pair0653 15 41 10 38 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0926.permutations
    pair_query0653.permutations (row_hnum_of_cached_queries integerGrams directData pair0926 pair0653 926 653 197 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0926
    pair_query0653 holo_map197 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 38 41 12 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    38 10 41 201 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1043 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 38 15 201 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2757 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    38 10 15 12 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2785 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0414 (by decide +kernel) )) scalar056_02)

theorem coefficient_0926_0708 :
    rowColumnCheck integerGrams directData pair0926 708 = true :=
  row_decoded_column integerGrams directData pair0926 pair0708 708 pair_query0708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926 pair0708 15 41 11 37 0 0 0 0 0 pair_query0926.permutations pair_query0708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0926 pair0708 926 708 197 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0708 holo_map197 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 37 41 4 1 33 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1327 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 37 11 41 193 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query0778 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 11 37 15 193 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2758 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 11 15 4 1 17 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_0926_0926 :
    rowColumnCheck integerGrams directData pair0926 926 = true :=
  row_decoded_column integerGrams directData pair0926 pair0926 926 pair_query0926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair0926 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926
    pair0926 15 41 15 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0926.permutations pair_query0926.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0926 pair0926 926 926 197 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0926 pair_query0926 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 41 41 0 0 15 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41
    15 41 197 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1046 ordered_query1046 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 15 41 15 197 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2762
    ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 15 15 0 0 41 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2762 (by decide +kernel) )) scalar056_13)

theorem coefficient_0926_2137 :
    rowColumnCheck integerGrams directData pair0926 2137 = true :=
  row_decoded_column integerGrams directData pair0926 pair2137 2137 pair_query2137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair2137 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0926
    pair2137 15 41 50 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0926.permutations pair_query2137.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0926 pair2137 926 2137 197 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0926 pair_query2137 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 62 41 81 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1055 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 50 41 148 3 6 14 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1067 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 62 15 148 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2797 ordered_query4169
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 50 15 81 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2809 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0926_2166 :
    rowColumnCheck integerGrams directData pair0926 2166 = true :=
  row_decoded_column integerGrams directData pair0926 pair2166 2166 pair_query2166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0926 pair2166 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0926 pair2166 15 41 52 60 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0926.permutations
    pair_query2166.permutations (row_hnum_of_cached_queries integerGrams directData pair0926 pair2166 926 2166 197 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0926
    pair_query2166 holo_map197 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 60 41 149 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1057 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    60 52 41 80 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1065 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 60 15 80 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2799 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 60 52 15 149 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2807 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0927_0236 :
    rowColumnCheck integerGrams directData pair0927 236 = true :=
  row_decoded_column integerGrams directData pair0927 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927 pair0236 15 42 3 41 0 0 0 0 0 pair_query0927.permutations pair_query0236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0927 pair0236 927 236 133 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0236 holo_map133 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 41
    42 64 1 13 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0557 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 41 3 42 197 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query0243 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 3 41 15 197 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2817 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 3 15 64 1 27 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1083 (by decide +kernel) )) scalar065_10)

theorem coefficient_0927_0298 :
    rowColumnCheck integerGrams directData pair0927 298 = true :=
  row_decoded_column integerGrams directData pair0927 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927 pair0298 15 42 4 40 0 0 0 0 0 pair_query0927.permutations pair_query0298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0927 pair0298 927 298 133 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0298 holo_map133 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 40
    42 196 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 40 4 42 65 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query0310 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 40 15 65 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2818 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 4 15 196 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0283
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0927_0359 :
    rowColumnCheck integerGrams directData pair0927 359 = true :=
  row_decoded_column integerGrams directData pair0927 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0359 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0927 pair0359 15 42 5 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0927.permutations
    pair_query0359.permutations (row_hnum_of_cached_queries integerGrams directData pair0927 pair0359 927 359 133 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0927
    pair_query0359 holo_map133 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 39 42 204 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    39 5 42 73 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1044 ordered_query0377 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 5 39 15 73 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2819
    ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 5 15 204 2 14 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2853 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0927_0419 :
    rowColumnCheck integerGrams directData pair0927 419 = true :=
  row_decoded_column integerGrams directData pair0927 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0419 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927
    pair0419 15 42 6 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0927.permutations pair_query0419.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0927 pair0419 927 419 133 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0419 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 38 42 76 2 27 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 6 42 201 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1043 ordered_query0444 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 38 15 201 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2820 ordered_query2561
    mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 6 15 76 2 14 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) )) scalar056_06)

theorem coefficient_0927_0478 :
    rowColumnCheck integerGrams directData pair0927 478 = true :=
  row_decoded_column integerGrams directData pair0927 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927 pair0478 15 42 7 37 0 0 0 0 0 pair_query0927.permutations pair_query0478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0927 pair0478 927 478 133 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0478 holo_map133 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 37
    42 68 1 33 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1327 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 37 7 42 193 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query0511 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 7 37 15 193 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2821 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 7 15 68 1 17 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_0927_0714 :
    rowColumnCheck integerGrams directData pair0927 714 = true :=
  row_decoded_column integerGrams directData pair0927 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0714 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927
    pair0714 15 42 11 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0927.permutations pair_query0714.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0927 pair0714 927 714 133 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0714 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 43 42 4 1 33 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1016 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1357 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 11 42 129 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1048 ordered_query0779 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 11 43 15 129 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2825 ordered_query2896
    mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 11 15 4 1 27 23 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1103 (by decide +kernel) )) scalar036_01)

theorem coefficient_0927_0927 :
    rowColumnCheck integerGrams directData pair0927 927 = true :=
  row_decoded_column integerGrams directData pair0927 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair0927 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927
    pair0927 15 42 15 42 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0927.permutations pair_query0927.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0927 pair0927 927 927 133 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0927 pair_query0927 holo_map133 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 42 42 0 0 15 42 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 15 42 133 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1047 ordered_query1047 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 15 42 15 133 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2829 ordered_query2829
    mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 15 15 0 0 42 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2856 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2829 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0927_2136 :
    rowColumnCheck integerGrams directData pair0927 2136 = true :=
  row_decoded_column integerGrams directData pair0927 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair2136 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0927 pair2136 15 42 50 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0927.permutations
    pair_query2136.permutations (row_hnum_of_cached_queries integerGrams directData pair0927 pair2136 927 2136 133 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0927
    pair_query2136 holo_map133 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 61 42 81 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1055 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    61 50 42 212 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1066 ordered_query3392 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 61 15 212 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2864 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    61 50 15 81 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2875 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0927_2151 :
    rowColumnCheck integerGrams directData pair0927 2151 = true :=
  row_decoded_column integerGrams directData pair0927 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0927 pair2151 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0927
    pair2151 15 42 51 60 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0927.permutations pair_query2151.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0927 pair2151 927 2151 133 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0927 pair_query2151 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 60 42 213 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1056 ordered_query4062 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 51 42 80 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1065 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 60 15 80 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2865
    ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 60 51 15 213 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2874 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0928_0040 :
    rowColumnCheck integerGrams directData pair0928 40 = true :=
  row_decoded_column integerGrams directData pair0928 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0040 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0928 pair0040 15 43 0 40 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0928.permutations
    pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair0040 928 40 129 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 40 43 192 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    40 0 43 65 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1045 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 40 15 65 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2881
    ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 0 15 192 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2921 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0928_0105 :
    rowColumnCheck integerGrams directData pair0928 105 = true :=
  row_decoded_column integerGrams directData pair0928 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0105 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928 pair0105 15 43 1 39 0 0 0 0 0 pair_query0928.permutations pair_query0105.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0928 pair0105 928 105 129 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0105 holo_map129 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    1 39 43 200 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 39 1 43 73 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1 39 15 73 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 1 15 200 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0928_0169 :
    rowColumnCheck integerGrams directData pair0928 169 = true :=
  row_decoded_column integerGrams directData pair0928 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928 pair0169 15 43 2 38 0 0 0 0 0 pair_query0928.permutations pair_query0169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0928 pair0169 928 169 129 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0169 holo_map129 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    2 38 43 72 2 19 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 38 2 43 201 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 38 15 201 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2883 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 2 15 72 2 14 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0928_0232 :
    rowColumnCheck integerGrams directData pair0928 232 = true :=
  row_decoded_column integerGrams directData pair0928 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0232 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0928 pair0232 15 43 3 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0928.permutations
    pair_query0232.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair0232 928 232 129 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query0232 holo_map129 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 37 43 64 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    37 3 43 193 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1042 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 3 37 15 193 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2884
    ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 3 15 64 1 17 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0683
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0928_0482 :
    rowColumnCheck integerGrams directData pair0928 482 = true :=
  row_decoded_column integerGrams directData pair0928 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0482 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0928 pair0482 15 43 7 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0928.permutations
    pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair0482 928 482 129 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 41 43 68 1 33 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1012 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 41 7 43 197 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1046 ordered_query0512 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 41 15 197 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2888 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 41 7 15 68 1 37 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2922 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503 (by decide +kernel) )) scalar063_00)

theorem coefficient_0928_0713 :
    rowColumnCheck integerGrams directData pair0928 713 = true :=
  row_decoded_column integerGrams directData pair0928 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0713 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0928 pair0713 15 43 11 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0928.permutations
    pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair0713 928 713 129 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 42 43 4 1 33 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1016 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    42 11 43 133 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1047 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 42 15 133 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2892
    ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 11 15 4 1 37 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2923 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0928_0928 :
    rowColumnCheck integerGrams directData pair0928 928 = true :=
  row_decoded_column integerGrams directData pair0928 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair0928 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928
    pair0928 15 43 15 43 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0928.permutations pair_query0928.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0928 pair0928 928 928 129 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query0928 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 43 43 0 0 15 43 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43
    15 43 129 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1048 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 43 15 129 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2896
    ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 15 15 0 0 43 15 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2924 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2896 (by decide +kernel) )) scalar063_06)

theorem coefficient_0928_1127 :
    rowColumnCheck integerGrams directData pair0928 1127 = true :=
  row_decoded_column integerGrams directData pair0928 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1127 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0928 pair1127 15 43 19 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0928.permutations
    pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair1127 928 1127 129 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 44 43 66 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1024 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    44 19 43 195 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1049 ordered_query1316 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 19 44 15 195 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2900
    ordered_query2963 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 19 15 66 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2925 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0928_1436 :
    rowColumnCheck integerGrams directData pair0928 1436 = true :=
  row_decoded_column integerGrams directData pair0928 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1436 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0928 pair1436 15 43 26 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0928.permutations
    pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair1436 928 1436 129 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 45 43 98 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1031 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    45 26 43 227 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1050 ordered_query1785 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 26 45 15 227 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2907
    ordered_query3030 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 26 15 98 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2926 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0928_1696 :
    rowColumnCheck integerGrams directData pair0928 1696 = true :=
  row_decoded_column integerGrams directData pair0928 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair1696 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0928 pair1696 15 43 33 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0928.permutations
    pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair1696 928 1696 129 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 46 43 96 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1038 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 46 33 43 225 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1051 ordered_query2254 mixed_map225 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 33 46 15 225 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2914 ordered_query3097 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    46 33 15 96 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2927 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0928_2081 :
    rowColumnCheck integerGrams directData pair0928 2081 = true :=
  row_decoded_column integerGrams directData pair0928 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928 pair2081 15 43 47 60 0 0 0 0 0 pair_query0928.permutations pair_query2081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0928 pair2081 928 2081 129 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2081 holo_map129 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    47 60 43 209 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 47 43 80 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 60 15 80 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2928 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 47 15 209 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2941 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0928_2099 :
    rowColumnCheck integerGrams directData pair0928 2099 = true :=
  row_decoded_column integerGrams directData pair0928 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2099 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0928 pair2099 15 43 48 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0928.permutations
    pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData pair0928 pair2099 928 2099 129 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0928
    pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 59 43 217 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1053 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 59 48 43 88 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1064 ordered_query3259 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 59 15 88 3 17 9 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2929 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 59 48 15 217 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2940 ordered_query3231 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0928_2116 :
    rowColumnCheck integerGrams directData pair0928 2116 = true :=
  row_decoded_column integerGrams directData pair0928 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2116 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928
    pair2116 15 43 49 58 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0928.permutations pair_query2116.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0928 pair2116 928 2116 129 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2116 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 58 43 89 3 4 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1054 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 49 43 216 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1063 ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49 58 15 216 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2930 ordered_query3901
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 58 49 15 89 3 15 9 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2939 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0928_2132 :
    rowColumnCheck integerGrams directData pair0928 2132 = true :=
  row_decoded_column integerGrams directData pair0928 pair2132 2132 pair_query2132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2132 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0928 pair2132 15 43 50 57 0 0 0 0 0 pair_query0928.permutations pair_query2132.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0928 pair2132 928 2132 129 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2132 holo_map129 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    50 57 43 81 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 50 43 208 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query3393 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50 57 15 208 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2931 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 50 15 81 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query3365
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0929_0929 :
    rowColumnCheck integerGrams directData pair0929 929 = true :=
  row_decoded_column integerGrams directData pair0929 pair0929 929 pair_query0929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair0929 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0929
    pair0929 15 44 15 44 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0929.permutations pair_query0929.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0929 pair0929 929 929 195 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0929 pair_query0929 holo_map195 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 44 44 0 0 15 44 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 44 15 44 195 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1049 ordered_query1049 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 15 44 15 195 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2963 ordered_query2963 mixed_map195
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 15 15 0 0 44 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2992 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2963 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0929_1126 :
    rowColumnCheck integerGrams directData pair0929 1126 = true :=
  row_decoded_column integerGrams directData pair0929 pair1126 1126 pair_query1126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair1126 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0929
    pair1126 15 44 19 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0929.permutations pair_query1126.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0929 pair1126 929 1126 195 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0929 pair_query1126 holo_map195
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 43 44 66 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1024 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 19 44 129 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1048 ordered_query1317 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 19 43 15 129 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2967 ordered_query2896
    mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 19 15 66 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2991 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0929_1261 :
    rowColumnCheck integerGrams directData pair0929 1261 = true :=
  row_decoded_column integerGrams directData pair0929 pair1261 1261 pair_query1261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair1261 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0929
    pair1261 15 44 22 40 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0929.permutations pair_query1261.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0929 pair1261 929 1261 195 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0929 pair_query1261 holo_map195
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 40 44 130 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1027 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 22 44 65 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1045 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 40 15 65 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2970 ordered_query2695 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 22 15 130 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2988 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0930_0930 :
    rowColumnCheck integerGrams directData pair0930 930 = true :=
  row_decoded_column integerGrams directData pair0930 pair0930 930 pair_query0930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair0930 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0930
    pair0930 15 45 15 45 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0930.permutations pair_query0930.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0930 pair0930 930 930 227 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0930 pair_query0930 holo_map227 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 45 45 0 0 15 45 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 45 15 45 227 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1050 ordered_query1050 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 15 45 15 227 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3030 ordered_query3030 mixed_map227
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 15 15 0 0 45 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3060 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3030 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0930_1434 :
    rowColumnCheck integerGrams directData pair0930 1434 = true :=
  row_decoded_column integerGrams directData pair0930 pair1434 1434 pair_query1434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair1434 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0930
    pair1434 15 45 26 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0930.permutations pair_query1434.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0930 pair1434 930 1434 227 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0930 pair_query1434 holo_map227
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 43 45 98 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1031 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 26 45 129 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1048 ordered_query1787 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 26 43 15 129 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3041 ordered_query2896
    mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 26 15 98 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0930_1548 :
    rowColumnCheck integerGrams directData pair0930 1548 = true :=
  row_decoded_column integerGrams directData pair0930 pair1548 1548 pair_query1548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair1548 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0930
    pair1548 15 45 29 40 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0930.permutations pair_query1548.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0930 pair1548 930 1548 227 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0930 pair_query1548 holo_map227
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 40 45 162 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1034 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 29 45 65 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1045 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 40 15 65 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3044 ordered_query2695 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 40 29 15 162 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3055 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0931_0931 :
    rowColumnCheck integerGrams directData pair0931 931 = true :=
  row_decoded_column integerGrams directData pair0931 pair0931 931 pair_query0931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair0931 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0931
    pair0931 15 46 15 46 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0931.permutations pair_query0931.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0931 pair0931 931 931 225 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0931 pair_query0931 holo_map225 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 46 46 0 0 15 46 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 46 15 46 225 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1051 ordered_query1051 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 15 46 15 225 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3097 ordered_query3097 mixed_map225
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 15 15 0 0 46 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3128 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3097 (by decide +kernel) ))
    scalar036_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
