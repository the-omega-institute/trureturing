/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch005.coefficient_1925_1704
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1925_1704 :
    rowColumnCheck integerGrams directData pair1925 1704 = true :=
  row_decoded_column integerGrams directData pair1925 pair1704 1704 pair_query1704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1704 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1925 pair1704 40 65 33 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1925.permutations
    pair_query1704.permutations (row_hnum_of_cached_queries integerGrams directData pair1925 pair1704 1925 1704 179 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1925
    pair_query1704 holo_map179 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 54 65 33 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2713 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 54 33 65 146 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2734 ordered_query2276 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 33 54 40 146 3 12 15 18 1 (-1) 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4388 ordered_query3658 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 54 33 40 33 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4409 ordered_query2251
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) )) scalar056_02)

theorem coefficient_1925_1925 :
    rowColumnCheck integerGrams directData pair1925 1925 = true :=
  row_decoded_column integerGrams directData pair1925 pair1925 1925 pair_query1925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1925 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1925
    pair1925 40 65 40 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1925.permutations pair_query1925.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1925 pair1925 1925 1925 179 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1925 holo_map179
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 65 65 0 0 40 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2745 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 65
    40 65 179 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2745 ordered_query2745 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 40 65 40 179 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4395
    ordered_query4395 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 40 40 0 0 65 40 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4395 (by decide +kernel) )) scalar056_13)

theorem coefficient_1925_2040 :
    rowColumnCheck integerGrams directData pair1925 2040 = true :=
  row_decoded_column integerGrams directData pair1925 pair2040 2040 pair_query2040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair2040 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1925
    pair2040 40 65 45 60 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1925.permutations pair_query2040.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1925 pair2040 1925 2040 179 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1925 pair_query2040
    holo_map179 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 60 65 162 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query2725 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 45 65 17 1 23 28 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 60 40 17 1 38 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4400
    ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 45 40 162 2 16 14
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4415 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1926_0251 :
    rowColumnCheck integerGrams directData pair1926 251 = true :=
  row_decoded_column integerGrams directData pair1926 pair0251 251 pair_query0251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair0251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926 pair0251 40 66 3 56 0 0 0 0 0 pair_query1926.permutations pair_query0251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1926 pair0251 1926 251 177 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1926 pair_query0251 holo_map177 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    3 56 66 1 1 13 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2683 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 56 3 66 176 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2736 ordered_query0267 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 56 40 176 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4425 ordered_query3792
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 3 40 1 1 39 3 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_1926_1138 :
    rowColumnCheck integerGrams directData pair1926 1138 = true :=
  row_decoded_column integerGrams directData pair1926 pair1138 1138 pair_query1138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1138 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1926 pair1138 40 66 19 55 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1926.permutations
    pair_query1138.permutations (row_hnum_of_cached_queries integerGrams directData pair1926 pair1138 1926 1138 177 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1926
    pair_query1138 holo_map177 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 19 55 66 3 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2699 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 55 19 66 178 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2735 ordered_query1339 First066Data.first066_mixed_map178
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 19 55 40 178 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4441 ordered_query3725 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 55 19 40 3 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4477 ordered_query1313
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) )) scalar056_02)

theorem coefficient_1926_1445 :
    rowColumnCheck integerGrams directData pair1926 1445 = true :=
  row_decoded_column integerGrams directData pair1926 pair1445 1445 pair_query1445.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1445 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926
    pair1445 40 66 26 54 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1926.permutations pair_query1445.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1926 pair1445 1926 1445 177 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1445
    holo_map177 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 26 54 66 35 2 13 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2706 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 54 26 66 146 3 16 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2734 ordered_query1808 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 26 54 40 146 3 13 15 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4448 ordered_query3658 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 54 26 40 35 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4476 ordered_query1782
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) )) scalar056_06)

theorem coefficient_1926_1595 :
    rowColumnCheck integerGrams directData pair1926 1595 = true :=
  row_decoded_column integerGrams directData pair1926 pair1595 1595 pair_query1595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1595 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926 pair1595 40 66 30 50 0 0 0 0 0 pair_query1926.permutations pair_query1595.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1926 pair1595 1926 1595 177 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1595 holo_map177 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    30 50 66 161 3 8 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2710 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 50 30 66 16 1 33 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 50 40 16 1 19 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4452 ordered_query3390
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 50 30 40 161 3 17 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4472 ordered_query2050 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_1926_1630 :
    rowColumnCheck integerGrams directData pair1926 1630 = true :=
  row_decoded_column integerGrams directData pair1926 pair1630 1630 pair_query1630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1630 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926
    pair1630 40 66 31 49 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1926.permutations pair_query1630.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1926 pair1630 1926 1630 177 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1630
    holo_map177 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 31 49 66 169 3 10 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2711 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 49 31 66 24 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2729 ordered_query2143 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 49 40 24 2 16 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4453 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 49 31 40 169 3 17 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4471 ordered_query2117
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_05)

theorem coefficient_1926_1664 :
    rowColumnCheck integerGrams directData pair1926 1664 = true :=
  row_decoded_column integerGrams directData pair1926 pair1664 1664 pair_query1664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1664 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1926 pair1664 40 66 32 48 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1926.permutations
    pair_query1664.permutations (row_hnum_of_cached_queries integerGrams directData pair1926 pair1664 1926 1664 177 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1926
    pair_query1664 holo_map177 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 32 48 66 41 3 10 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2712 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 48 32 66 152 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2728 ordered_query2210 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 48 40 152 2 16 22 28 1 1 (-2556943669287072203584182165)
    (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4454 ordered_query3256 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 48 32 40 41 3 17 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4470 ordered_query2184
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_1926_1697 :
    rowColumnCheck integerGrams directData pair1926 1697 = true :=
  row_decoded_column integerGrams directData pair1926 pair1697 1697 pair_query1697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1697 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926 pair1697 40 66 33 47 0 0 0 0 0 pair_query1926.permutations pair_query1697.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1926 pair1697 1926 1697 177 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1697 holo_map177 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    33 47 66 33 2 13 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2713 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 47 33 66 144 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2727 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 47 40 144 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4455 ordered_query3189
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 33 40 33 2 25 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4469 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1926_1926 :
    rowColumnCheck integerGrams directData pair1926 1926 = true :=
  row_decoded_column integerGrams directData pair1926 pair1926 1926 pair_query1926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1926 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926
    pair1926 40 66 40 66 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1926.permutations pair_query1926.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1926 pair1926 1926 1926 177 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1926 holo_map177
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 66 66 0 0 40 66 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 66
    40 66 177 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2746 ordered_query2746 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 66 40 177 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4462 ordered_query4462 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 40 40 0 0 66 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4488 ordered_query2720 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4462 (by decide +kernel) )) scalar056_13)

theorem coefficient_1926_2061 :
    rowColumnCheck integerGrams directData pair1926 2061 = true :=
  row_decoded_column integerGrams directData pair1926 pair2061 2061 pair_query2061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair2061 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1926
    pair2061 40 66 46 60 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1926.permutations pair_query2061.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1926 pair2061 1926 2061 177 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1926 pair_query2061
    holo_map177 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 60 66 160 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query2726 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60
    46 66 17 1 23 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 60 40 17 1 39 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1593 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 60 46 40 160 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4482 ordered_query3122 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) )) scalar056_07)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
