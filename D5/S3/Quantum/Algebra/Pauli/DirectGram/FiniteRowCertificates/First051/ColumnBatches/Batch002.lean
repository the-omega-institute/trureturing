/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch002.coefficient_2149_0421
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2149_0421 :
    rowColumnCheck integerGrams directData pair2149 421 = true :=
  row_decoded_column integerGrams directData pair2149 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0421 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149
    pair0421 51 58 6 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2149.permutations pair_query0421.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2149 pair0421 2149 421 13 3 8 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2149 pair_query0421 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 40 58 153 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3423 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 6 58 148 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3457 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 40 51 148 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3892 ordered_query2731
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 6 51 153 2 26 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3926 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) )) scalar056_06)

theorem coefficient_2149_0480 :
    rowColumnCheck integerGrams directData pair2149 480 = true :=
  row_decoded_column integerGrams directData pair2149 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0480 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2149 pair0480 51 58 7 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2149.permutations
    pair_query0480.permutations (row_hnum_of_cached_queries integerGrams directData pair2149 pair0480 2149 480 13 3 8 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2149
    pair_query0480 holo_map013 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 39 58 145 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3424 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    39 7 58 156 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3456 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 39 51 156 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3893 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    39 7 51 145 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3925 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0758 (by decide +kernel) )) scalar056_02)

theorem coefficient_2149_0601 :
    rowColumnCheck integerGrams directData pair2149 601 = true :=
  row_decoded_column integerGrams directData pair2149 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0601 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2149 pair0601 51 58 9 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2149.permutations
    pair_query0601.permutations (row_hnum_of_cached_queries integerGrams directData pair2149 pair0601 2149 601 13 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2149
    pair_query0601 holo_map013 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 43 58 89 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3426 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 9 58 84 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query0661
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 43 51 84 2 11 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3895 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 9 51 89 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3929
    ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_2149_0822 :
    rowColumnCheck integerGrams directData pair2149 822 = true :=
  row_decoded_column integerGrams directData pair2149 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair0822 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149
    pair0822 51 58 13 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2149.permutations pair_query0822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2149 pair0822 2149 822 13 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2149 pair_query0822 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 42 58 93 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3430 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 13 58 80 2 23 2 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 42 51 80 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3899
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 13 51 93 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3928 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2149_2101 :
    rowColumnCheck integerGrams directData pair2149 2101 = true :=
  row_decoded_column integerGrams directData pair2149 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair2101 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149
    pair2101 51 58 48 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2149.permutations pair_query2101.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2149 pair2101 2149 2101 13 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2149 pair_query2101 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 61 58 12 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3465 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 48 58 1 1 24 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 61 51 1 1 31 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3934
    ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 48 51 12 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3947 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2149_2149 :
    rowColumnCheck integerGrams directData pair2149 2149 = true :=
  row_decoded_column integerGrams directData pair2149 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2149 pair2149 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2149
    pair2149 51 58 51 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2149.permutations pair_query2149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2149 pair2149 2149 2149 13 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2149 pair_query2149 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 58 58 0 0 51 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58
    51 58 13 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3475 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 58 51 13 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3937
    ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 51 51 0 0 58 51 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3937 (by decide +kernel) )) scalar056_13)

theorem coefficient_2150_0172 :
    rowColumnCheck integerGrams directData pair2150 172 = true :=
  row_decoded_column integerGrams directData pair2150 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150 pair0172 51 59 2 41 0 0 0 0 0 pair_query2150.permutations pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2150 pair0172 2150 172 141 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2150 pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2
    41 59 157 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 2 59 16 1 24 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 41 51 16 1 12 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3955 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 2 51 157 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3994 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2150_0297 :
    rowColumnCheck integerGrams directData pair2150 297 = true :=
  row_decoded_column integerGrams directData pair2150 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150 pair0297 51 59 4 39 0 0 0 0 0 pair_query2150.permutations pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2150 pair0297 2150 297 141 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2150 pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4
    39 59 17 1 14 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 39 4 59 156 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 4 39 51 156 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3957 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 4 51 17 1 32 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query0319
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) )) scalar065_10)

theorem coefficient_2150_0360 :
    rowColumnCheck integerGrams directData pair2150 360 = true :=
  row_decoded_column integerGrams directData pair2150 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0360 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2150 pair0360 51 59 5 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2150.permutations
    pair_query0360.permutations (row_hnum_of_cached_queries integerGrams directData pair2150 pair0360 2150 360 141 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2150
    pair_query0360 holo_map141 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 40 59 25 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3422 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    40 5 59 148 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3457 ordered_query0394 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 40 51 148 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3958 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    40 5 51 25 2 26 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3993 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0730 (by decide +kernel) )) scalar056_02)

theorem coefficient_2150_0418 :
    rowColumnCheck integerGrams directData pair2150 418 = true :=
  row_decoded_column integerGrams directData pair2150 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150 pair0418 51 59 6 37 0 0 0 0 0 pair_query2150.permutations pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2150 pair0418 2150 418 141 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2150 pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6
    37 59 153 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 6 59 20 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 37 51 20 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3959 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 6 51 153 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3990 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_2150_0479 :
    rowColumnCheck integerGrams directData pair2150 479 = true :=
  row_decoded_column integerGrams directData pair2150 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0479 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150
    pair0479 51 59 7 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2150.permutations pair_query0479.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2150 pair0479 2150 479 141 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2150 pair_query0479 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 38 59 145 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3424 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 7 59 28 3 15 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3455 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 38 51 28 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3960 ordered_query2597
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 7 51 145 2 26 2 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3991 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) )) scalar056_06)

theorem coefficient_2150_0658 :
    rowColumnCheck integerGrams directData pair2150 658 = true :=
  row_decoded_column integerGrams directData pair2150 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0658 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2150 pair0658 51 59 10 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2150.permutations
    pair_query0658.permutations (row_hnum_of_cached_queries integerGrams directData pair2150 pair0658 2150 658 141 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2150
    pair_query0658 holo_map141 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 43 59 217 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3427 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 10 59 84 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query0729
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 43 51 84 2 12 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3963 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 10 51 217 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query3996 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_2150_0875 :
    rowColumnCheck integerGrams directData pair2150 875 = true :=
  row_decoded_column integerGrams directData pair2150 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair0875 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150
    pair0875 51 59 14 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2150.permutations pair_query0875.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2150 pair0875 2150 875 141 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2150 pair_query0875 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 42 59 221 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3431 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 14 59 80 2 23 3 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 42 51 80 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3967
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 14 51 221 3 16 6
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3995 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2150_2119 :
    rowColumnCheck integerGrams directData pair2150 2119 = true :=
  row_decoded_column integerGrams directData pair2150 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair2119 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150
    pair2119 51 59 49 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2150.permutations pair_query2119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2150 pair2119 2150 2119 141 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2150 pair_query2119 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 61 59 140 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3466 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 49 59 1 1 24 22 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 61 51 1 1 32 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4002
    ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 49 51 140 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4014 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2150_2150 :
    rowColumnCheck integerGrams directData pair2150 2150 = true :=
  row_decoded_column integerGrams directData pair2150 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2150 pair2150 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2150
    pair2150 51 59 51 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2150.permutations pair_query2150.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2150 pair2150 2150 2150 141 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2150 pair_query2150 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 59 59 0 0 51 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3476 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59
    51 59 141 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3476 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 51 59 51 141 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4004
    ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 51 51 0 0 59 51 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4004 (by decide +kernel) )) scalar056_13)

theorem coefficient_2151_0236 :
    rowColumnCheck integerGrams directData pair2151 236 = true :=
  row_decoded_column integerGrams directData pair2151 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151 pair0236 51 60 3 41 0 0 0 0 0 pair_query2151.permutations pair_query0236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2151 pair0236 2151 236 133 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2151 pair_query0236 holo_map133 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3
    41 60 149 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 3 60 16 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 41 51 16 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4023 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 3 51 149 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4061 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2151_0298 :
    rowColumnCheck integerGrams directData pair2151 298 = true :=
  row_decoded_column integerGrams directData pair2151 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151 pair0298 51 60 4 40 0 0 0 0 0 pair_query2151.permutations pair_query0298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2151 pair0298 2151 298 133 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2151 pair_query0298 holo_map133 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4
    40 60 17 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 40 4 60 148 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 4 40 51 148 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4024 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 4 51 17 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query0319
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )) scalar065_10)

theorem coefficient_2151_0359 :
    rowColumnCheck integerGrams directData pair2151 359 = true :=
  row_decoded_column integerGrams directData pair2151 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0359 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151
    pair0359 51 60 5 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2151.permutations pair_query0359.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2151 pair0359 2151 359 133 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2151 pair_query0359 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 39 60 25 2 11 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3422 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 5 60 156 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3456 ordered_query0395 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 39 51 156 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4025 ordered_query2664
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 5 51 25 2 27 2 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4059 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) )) scalar056_06)

theorem coefficient_2151_0419 :
    rowColumnCheck integerGrams directData pair2151 419 = true :=
  row_decoded_column integerGrams directData pair2151 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0419 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2151 pair0419 51 60 6 38 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2151.permutations
    pair_query0419.permutations (row_hnum_of_cached_queries integerGrams directData pair2151 pair0419 2151 419 133 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2151
    pair_query0419 holo_map133 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 38 60 153 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3423 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    38 6 60 28 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3455 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 38 51 28 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4026
    ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 6 51 153 2 27 2 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4058 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758
    (by decide +kernel) )) scalar056_02)

theorem coefficient_2151_0478 :
    rowColumnCheck integerGrams directData pair2151 478 = true :=
  row_decoded_column integerGrams directData pair2151 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151 pair0478 51 60 7 37 0 0 0 0 0 pair_query2151.permutations pair_query0478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2151 pair0478 2151 478 133 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2151 pair_query0478 holo_map133 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7
    37 60 145 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3424 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 7 60 20 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 37 51 20 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4027 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 7 51 145 2 25 2 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4057 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_2151_0714 :
    rowColumnCheck integerGrams directData pair2151 714 = true :=
  row_decoded_column integerGrams directData pair2151 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0714 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2151 pair0714 51 60 11 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2151.permutations
    pair_query0714.permutations (row_hnum_of_cached_queries integerGrams directData pair2151 pair0714 2151 714 133 3 8 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2151
    pair_query0714 holo_map133 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 43 60 209 3 13 15 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3428 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 11 60 84 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query0797
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 43 51 84 2 13 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4031 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 11 51 209 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query4063 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_2151_0927 :
    rowColumnCheck integerGrams directData pair2151 927 = true :=
  row_decoded_column integerGrams directData pair2151 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair0927 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151
    pair0927 51 60 15 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2151.permutations pair_query0927.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2151 pair0927 2151 927 133 3 8 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2151 pair_query0927 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 42 60 213 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3432 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 15 60 80 2 23 4 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 42 51 80 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4035
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 15 51 213 3 16 6
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4062 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2151_2136 :
    rowColumnCheck integerGrams directData pair2151 2136 = true :=
  row_decoded_column integerGrams directData pair2151 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair2136 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151
    pair2136 51 60 50 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2151.permutations pair_query2136.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2151 pair2136 2151 2136 133 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2151 pair_query2136 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 61 60 132 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3467 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 50 60 1 1 24 23 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 50 61 51 1 1 33 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4070
    ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 50 51 132 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4081 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2151_2151 :
    rowColumnCheck integerGrams directData pair2151 2151 = true :=
  row_decoded_column integerGrams directData pair2151 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2151 pair2151 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2151
    pair2151 51 60 51 60 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2151.permutations pair_query2151.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2151 pair2151 2151 2151 133 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2151 pair_query2151 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 60 60 0 0 51 60 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60
    51 60 133 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3477 ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 60 51 133 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4071
    ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 51 51 0 0 60 51 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4080 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4071 (by decide +kernel) )) scalar056_13)

theorem coefficient_2152_0037 :
    rowColumnCheck integerGrams directData pair2152 37 = true :=
  row_decoded_column integerGrams directData pair2152 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0037 51 61 0 37 0 0 0 0 0 pair_query2152.permutations pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0037 2152 37 1 1 14 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 37
    61 21 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 0 61 20 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 37 51 20 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4087 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 0 51 21 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4124 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0104 :
    rowColumnCheck integerGrams directData pair2152 104 = true :=
  row_decoded_column integerGrams directData pair2152 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0104 51 61 1 38 0 0 0 0 0 pair_query2152.permutations pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0104 2152 104 1 1 14 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1
    38 61 29 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 38 1 61 28 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 38 51 28 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 1 51 29 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4125 ordered_query0118 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0170 :
    rowColumnCheck integerGrams directData pair2152 170 = true :=
  row_decoded_column integerGrams directData pair2152 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0170 51 61 2 39 0 0 0 0 0 pair_query2152.permutations pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0170 2152 170 1 1 14 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2
    39 61 157 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 39 2 61 156 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 39 51 156 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4089 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 2 51 157 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4126 ordered_query0185 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0235 :
    rowColumnCheck integerGrams directData pair2152 235 = true :=
  row_decoded_column integerGrams directData pair2152 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0235 51 61 3 40 0 0 0 0 0 pair_query2152.permutations pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0235 2152 235 1 1 14 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3
    40 61 149 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 40 3 61 148 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 40 51 148 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4090 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 3 51 149 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4127 ordered_query0252 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0299 :
    rowColumnCheck integerGrams directData pair2152 299 = true :=
  row_decoded_column integerGrams directData pair2152 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0299 51 61 4 41 0 0 0 0 0 pair_query2152.permutations pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0299 2152 299 1 1 14 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4
    41 61 17 1 14 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0584 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 4 61 16 1 24 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0329 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0964 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 4 41 51 16 1 14 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4091 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 4 51 17 1 34 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4128 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1364 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0542 :
    rowColumnCheck integerGrams directData pair2152 542 = true :=
  row_decoded_column integerGrams directData pair2152 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0542 51 61 8 42 0 0 0 0 0 pair_query2152.permutations pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0542 2152 542 1 1 14 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8
    42 61 81 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 42 8 61 80 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 42 51 80 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query2865
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 8 51 81 2 27 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4129 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0769 :
    rowColumnCheck integerGrams directData pair2152 769 = true :=
  row_decoded_column integerGrams directData pair2152 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0769 51 61 12 43 0 0 0 0 0 pair_query2152.permutations pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0769 2152 769 1 1 14 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12
    43 61 85 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 12 61 84 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3460 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 43 51 84 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query2932
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 12 51 85 2 26 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4130 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_0980 :
    rowColumnCheck integerGrams directData pair2152 980 = true :=
  row_decoded_column integerGrams directData pair2152 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair0980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair0980 51 61 16 44 0 0 0 0 0 pair_query2152.permutations pair_query0980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair0980 2152 980 1 1 14 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query0980 holo_map001 holo_dim1 holo_nums1 entry_holo1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 16
    44 61 23 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 44 16 61 22 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3461 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 44 51 22 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4103 ordered_query2999
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 16 51 23 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4131 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_1310 :
    rowColumnCheck integerGrams directData pair2152 1310 = true :=
  row_decoded_column integerGrams directData pair2152 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair1310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair1310 51 61 23 45 0 0 0 0 0 pair_query2152.permutations pair_query1310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair1310 2152 1310 1 1 14 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query1310 holo_map001 holo_dim1 holo_nums1 entry_holo1_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23
    45 61 55 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query3076 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 45 23 61 54 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3462 ordered_query1602 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 23 45 51 54 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4110 ordered_query3066
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 23 51 55 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4132 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_1591 :
    rowColumnCheck integerGrams directData pair2152 1591 = true :=
  row_decoded_column integerGrams directData pair2152 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair1591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152 pair1591 51 61 30 46 0 0 0 0 0 pair_query2152.permutations pair_query1591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2152 pair1591 2152 1591 1 1 14 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query1591 holo_map001 holo_dim1 holo_nums1 entry_holo1_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30
    46 61 53 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 46 30 61 52 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3463 ordered_query2071 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 30 46 51 52 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4117 ordered_query3133
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 30 51 53 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4133 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2152_2078 :
    rowColumnCheck integerGrams directData pair2152 2078 = true :=
  row_decoded_column integerGrams directData pair2152 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2078 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2078 51 61 47 57 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2152.permutations
    pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2078 2152 2078 1 1 14 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 57 61 4 1 18 9 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3464 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    57 47 61 5 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3474 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 57 51 5 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query4134
    ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 47 51 4 1 19 8 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query4144 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0768
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2152_2098 :
    rowColumnCheck integerGrams directData pair2152 2098 = true :=
  row_decoded_column integerGrams directData pair2152 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2098 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2098 51 61 48 58 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2098 2152 2098 1 1 14 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 58 61 12 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3465 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    58 48 61 13 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3475 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 58 51 13 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4135
    ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 48 51 12 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4145 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2152_2117 :
    rowColumnCheck integerGrams directData pair2152 2117 = true :=
  row_decoded_column integerGrams directData pair2152 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2117 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2117 51 61 49 59 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2117 2152 2117 1 1 14 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 59 61 140 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3466 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    59 49 61 141 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3476 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 59 51 141 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4136
    ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 49 51 140 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4146 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2152_2135 :
    rowColumnCheck integerGrams directData pair2152 2135 = true :=
  row_decoded_column integerGrams directData pair2152 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2135 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2135 51 61 50 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2135 2152 2135 1 1 14 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 60 61 132 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3467 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    60 50 61 133 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3477 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 60 51 133 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4137
    ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 50 51 132 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4147 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2152_2152 :
    rowColumnCheck integerGrams directData pair2152 2152 = true :=
  row_decoded_column integerGrams directData pair2152 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2152 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2152
    pair2152 51 61 51 61 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2152.permutations pair_query2152.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2152 pair2152 2152 2152 1 1 14 14 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2152 pair_query2152 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 61 61 0 0 51 61 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61
    51 61 1 1 24 24 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 61 51 1 1 34 34 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4138 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1394 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 51 51 0 0 61 51 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4148 ordered_query3468 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4138 (by decide +kernel) )) scalar065_14)

theorem coefficient_2152_2168 :
    rowColumnCheck integerGrams directData pair2152 2168 = true :=
  row_decoded_column integerGrams directData pair2152 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2168 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2168 51 61 52 62 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2152.permutations
    pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2168 2152 2168 1 1 14 15 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 62 61 64 1 38 29 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3469 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1549 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    62 52 61 65 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3479 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 62 51 65 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4139 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    62 52 51 64 1 39 28 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4149 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1588 (by decide +kernel) )) scalar065_13)

theorem coefficient_2152_2183 :
    rowColumnCheck integerGrams directData pair2152 2183 = true :=
  row_decoded_column integerGrams directData pair2152 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2183 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2183 51 61 53 63 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2152.permutations
    pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2183 2152 2183 1 1 14 16 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 63 61 68 1 28 39 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3470 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    63 53 61 69 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3480 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 63 51 69 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4140 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    63 53 51 68 1 29 38 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4150 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1198 (by decide +kernel) )) scalar065_13)

theorem coefficient_2152_2197 :
    rowColumnCheck integerGrams directData pair2152 2197 = true :=
  row_decoded_column integerGrams directData pair2152 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2197 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2197 51 61 54 64 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2197 2152 2197 1 1 14 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 64 61 6 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3471 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    64 54 61 7 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3481 ordered_query3679 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 54 64 51 7 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4141
    ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 54 51 6 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4151 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2152_2210 :
    rowColumnCheck integerGrams directData pair2152 2210 = true :=
  row_decoded_column integerGrams directData pair2152 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2210 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2210 51 61 55 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2210 2152 2210 1 1 14 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 65 61 38 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3472 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    65 55 61 39 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3482 ordered_query3746 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 55 65 51 39 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4142
    ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 55 51 38 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4152 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2152_2222 :
    rowColumnCheck integerGrams directData pair2152 2222 = true :=
  row_decoded_column integerGrams directData pair2152 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2152 pair2222 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2152 pair2222 51 61 56 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2152.permutations
    pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData pair2152 pair2222 2152 2222 1 1 14 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2152
    pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 66 61 36 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3473 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 66 56 61 37 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3483 ordered_query3813 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 56 66 51 37 3 16 17 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4143 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 66 56 51 36 2 7 15 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4153 ordered_query3803
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211 (by decide +kernel) )) scalar065_12)

theorem coefficient_2153_0043 :
    rowColumnCheck integerGrams directData pair2153 43 = true :=
  row_decoded_column integerGrams directData pair2153 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0043 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153
    pair0043 51 62 0 43 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query2153.permutations pair_query0043.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2153 pair0043 2153 43 65 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query0043 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 43 62 21 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query3417 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 0 62 84 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3460 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 43 51 84 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4154
    ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 0 51 21 2 26 0 28
    (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4197 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_04)

theorem coefficient_2153_0300 :
    rowColumnCheck integerGrams directData pair2153 300 = true :=
  row_decoded_column integerGrams directData pair2153 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153 pair0300 51 62 4 42 0 0 0 0 0 pair_query2153.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2153 pair0300 2153 300 65 2 13 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 4 42 62 17 1 14 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 4 62 80 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query0330 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 42 51 80 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query4158 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42
    4 51 17 1 35 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2153_0541 :
    rowColumnCheck integerGrams directData pair2153 541 = true :=
  row_decoded_column integerGrams directData pair2153 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153 pair0541 51 62 8 41 0 0 0 0 0 pair_query2153.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2153 pair0541 2153 541 65 2 13 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 8 41 62 81 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 8 62 16 1 24 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 41 51 16 1 15 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4162 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 8 51 81 2 26 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4195 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_2153_0763 :
    rowColumnCheck integerGrams directData pair2153 763 = true :=
  row_decoded_column integerGrams directData pair2153 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0763 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair0763 51 62 12 37 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query2153.permutations
    pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair0763 2153 763 65 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 37 62 85 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3429 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 12 62 20 2 21 9 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3454 ordered_query0866
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 37 51 20 2 18 24 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4166 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 12 51 85 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4191
    ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_2153_0818 :
    rowColumnCheck integerGrams directData pair2153 818 = true :=
  row_decoded_column integerGrams directData pair2153 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0818 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair0818 51 62 13 38 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair0818 2153 818 65 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 38 62 93 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3430 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 38 13 62 28 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3455 ordered_query0933 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 38 51 28 3 12 16 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4167 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 38 13 51 93 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4192 ordered_query0922 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_0872 :
    rowColumnCheck integerGrams directData pair2153 872 = true :=
  row_decoded_column integerGrams directData pair2153 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0872 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair0872 51 62 14 39 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair0872 2153 872 65 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 39 62 221 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3431 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 39 14 62 156 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3456 ordered_query1000 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 39 51 156 3 12 16 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4168 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 39 14 51 221 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4193 ordered_query0989 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_0925 :
    rowColumnCheck integerGrams directData pair2153 925 = true :=
  row_decoded_column integerGrams directData pair2153 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair0925 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair0925 51 62 15 40 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair0925 2153 925 65 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 40 62 213 3 12 14 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3432 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 40 15 62 148 3 15 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3457 ordered_query1067 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 40 51 148 3 12 16 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4169 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 40 15 51 213 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4194 ordered_query1056 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_1265 :
    rowColumnCheck integerGrams directData pair2153 1265 = true :=
  row_decoded_column integerGrams directData pair2153 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair1265 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair1265 51 62 22 44 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair1265 2153 1265 65 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 44 62 87 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3439 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 44 22 62 22 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3461 ordered_query1536
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 22 44 51 22 3 9 17 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4176 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 22 51 87 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4198
    ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_1553 :
    rowColumnCheck integerGrams directData pair2153 1553 = true :=
  row_decoded_column integerGrams directData pair2153 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair1553 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair1553 51 62 29 45 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair1553 2153 1553 65 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 45 62 119 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3446 ordered_query3077 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 45 29 62 54 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3462 ordered_query2005
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 29 45 51 54 3 9 17 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4183 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 45 29 51 119 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query4199 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_1792 :
    rowColumnCheck integerGrams directData pair2153 1792 = true :=
  row_decoded_column integerGrams directData pair2153 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair1792 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2153 pair1792 51 62 36 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2153.permutations
    pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair1792 2153 1792 65 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2153
    pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 46 62 117 3 9 15 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3453 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 46 36 62 52 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3463 ordered_query2474
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 46 51 52 3 9 17 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4190 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 36 51 117 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query4200 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_2153_2084 :
    rowColumnCheck integerGrams directData pair2153 2084 = true :=
  row_decoded_column integerGrams directData pair2153 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153 pair2084 51 62 47 63 0 0 0 0 0 pair_query2153.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2153 pair2084 2153 2084 65 2 13 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 47 63 62 4 1 18 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0759 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 63 47 62 69 2 22 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 63 51 69 2 25 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 47 51 4 1 29 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query3200 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1168 (by decide +kernel) )) scalar065_10)

theorem coefficient_2153_2153 :
    rowColumnCheck integerGrams directData pair2153 2153 = true :=
  row_decoded_column integerGrams directData pair2153 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair2153 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153
    pair2153 51 62 51 62 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2153.permutations pair_query2153.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2153 pair2153 2153 2153 65 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query2153 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 62 62 0 0 51 62 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62
    51 62 65 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3479 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 62 51 65 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4205
    ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 51 51 0 0 62 51 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4216 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4205 (by decide +kernel) )) scalar056_15)

theorem coefficient_2153_2167 :
    rowColumnCheck integerGrams directData pair2153 2167 = true :=
  row_decoded_column integerGrams directData pair2153 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair2167 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2153 pair2167 51 62 52 61 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2153.permutations
    pair_query2167.permutations (row_hnum_of_cached_queries integerGrams directData pair2153 pair2167 2153 2167 65 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query2153 pair_query2167 holo_map065 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 61 62 64 1 38 39 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3469 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 61 52 62 1 1 24 25 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3478 ordered_query3546
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 61 51 1 1 35 34 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4206 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 52 51 64 1 29 28 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4215
    ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1188 (by decide +kernel) )) scalar056_11)

theorem coefficient_2153_2177 :
    rowColumnCheck integerGrams directData pair2153 2177 = true :=
  row_decoded_column integerGrams directData pair2153 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2153 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2153 pair2177 51 62 53 57 0 0 0 0 0 pair_query2153.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2153 pair2177 2153 2177 65 2 13 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2153 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 53 57 62 68 1 28 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 57 53 62 5 2 21 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 57 51 5 2 26 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4207 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 53 51 68 1 19 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4211 ordered_query3602
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0798 (by decide +kernel) )) scalar065_10)

theorem coefficient_2154_0042 :
    rowColumnCheck integerGrams directData pair2154 42 = true :=
  row_decoded_column integerGrams directData pair2154 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0042 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2154 pair0042 51 63 0 42 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query2154.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair2154 pair0042 2154 42 69 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query2154
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 42 63 21 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query3417 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    42 0 63 80 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query3459 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 42 51 80 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query4221 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 42 0 51 21 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4263 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_2154_0301 :
    rowColumnCheck integerGrams directData pair2154 301 = true :=
  row_decoded_column integerGrams directData pair2154 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154 pair0301 51 63 4 43 0 0 0 0 0 pair_query2154.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2154 pair0301 2154 301 69 2 12 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 4 43 63 17 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 4 63 84 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3460 ordered_query0331 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 43 51 84 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query4225 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43
    4 51 17 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2154_0537 :
    rowColumnCheck integerGrams directData pair2154 537 = true :=
  row_decoded_column integerGrams directData pair2154 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0537 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair0537 51 63 8 37 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query2154.permutations pair_query0537.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair0537 2154 537 69 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0537 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 37 63 81 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query3425 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 8 63 20 2 21 8 28 (-1)
    1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3454 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 37 51 20 2 19 24 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4229
    ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 8 51 81 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4258 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_00)

theorem coefficient_2154_0596 :
    rowColumnCheck integerGrams directData pair2154 596 = true :=
  row_decoded_column integerGrams directData pair2154 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0596 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair0596 51 63 9 38 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query0596.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair0596 2154 596 69 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0596 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 38 63 89 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3426 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 9 63 28 3 15 5 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3455 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 38 51 28 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4230 ordered_query2597
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 9 51 89 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4259 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_0654 :
    rowColumnCheck integerGrams directData pair2154 654 = true :=
  row_decoded_column integerGrams directData pair2154 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0654 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair0654 51 63 10 39 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query0654.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair0654 2154 654 69 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0654 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 39 63 217 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3427 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 10 63 156 3 15 5 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3456 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 39 51 156 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4231 ordered_query2664
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 10 51 217 3 17 5 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4260 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_0711 :
    rowColumnCheck integerGrams directData pair2154 711 = true :=
  row_decoded_column integerGrams directData pair2154 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0711 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair0711 51 63 11 40 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query0711.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair0711 2154 711 69 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0711 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 40 63 209 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3428 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 11 63 148 3 15 5 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3457 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0275
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 40 51 148 3 13 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4232 ordered_query2731
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 11 51 209 3 17 5 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4261 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_0767 :
    rowColumnCheck integerGrams directData pair2154 767 = true :=
  row_decoded_column integerGrams directData pair2154 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154 pair0767 51 63 12 41 0 0 0 0 0 pair_query2154.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2154 pair0767 2154 767 69 2 12 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 12 41 63 85 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 12 63 16 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 41 51 16 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 12 51 85 2 27 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4262 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_2154_1220 :
    rowColumnCheck integerGrams directData pair2154 1220 = true :=
  row_decoded_column integerGrams directData pair2154 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair1220 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair1220 51 63 21 44 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query1220.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair1220 2154 1220 69 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query1220 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 44 63 83 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3438 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 44 21 63 22 3 14 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3461 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 44 51 22 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4242
    ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 21 51 83 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4265 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_1515 :
    rowColumnCheck integerGrams directData pair2154 1515 = true :=
  row_decoded_column integerGrams directData pair2154 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair1515 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair1515 51 63 28 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query1515.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair1515 2154 1515 69 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query1515 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 45 63 115 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3445 ordered_query3078 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45 28 63 54 3 14 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3462 ordered_query1939 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 28 45 51 54 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4249
    ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 45 28 51 115 3 16 3
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4266 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_1761 :
    rowColumnCheck integerGrams directData pair2154 1761 = true :=
  row_decoded_column integerGrams directData pair2154 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair1761 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair1761 51 63 35 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2154.permutations pair_query1761.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair1761 2154 1761 69 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query1761 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 46 63 113 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3452 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46
    35 63 52 3 14 3 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3463 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 46 51 52 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4256 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 46 35 51 113 3 16 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4267 ordered_query2396 First066Data.first066_mixed_map113
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_01)

theorem coefficient_2154_2083 :
    rowColumnCheck integerGrams directData pair2154 2083 = true :=
  row_decoded_column integerGrams directData pair2154 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154 pair2083 51 63 47 62 0 0 0 0 0 pair_query2154.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2154 pair2083 2154 2083 69 2 12 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 47 62 63 4 1 18 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0749 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 62 47 63 65 2 23 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3479 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 62 51 65 2 25 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4268 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 47 51 4 1 39 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query3200 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1568 (by decide +kernel) )) scalar065_10)

theorem coefficient_2154_2154 :
    rowColumnCheck integerGrams directData pair2154 2154 = true :=
  row_decoded_column integerGrams directData pair2154 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair2154 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154
    pair2154 51 63 51 63 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2154.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2154 pair2154 2154 2154 69 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 63 63 0 0 51 63 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63
    51 63 69 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 63 51 69 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4272
    ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 51 51 0 0 63 51 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4284 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4272 (by decide +kernel) )) scalar056_15)

theorem coefficient_2154_2163 :
    rowColumnCheck integerGrams directData pair2154 2163 = true :=
  row_decoded_column integerGrams directData pair2154 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2154 pair2163 51 63 52 57 0 0 0 0 0 pair_query2154.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2154 pair2163 2154 2163 69 2 12 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2154 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 52 57 63 64 1 38 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1529 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 57 52 63 5 2 21 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 57 51 5 2 27 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4273 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 52 51 64 1 19 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query3535
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0788 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
