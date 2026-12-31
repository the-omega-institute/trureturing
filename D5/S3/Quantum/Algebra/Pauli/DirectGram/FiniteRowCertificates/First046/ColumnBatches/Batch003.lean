/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch003.coefficient_2063_1231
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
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

theorem coefficient_2063_1231 :
    rowColumnCheck integerGrams directData pair2063 1231 = true :=
  row_decoded_column integerGrams directData pair2063 pair1231 1231 pair_query1231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1231 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063
    pair1231 46 62 21 55 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2063.permutations pair_query1231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2063 pair1231 2063 1231 117 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2063 pair_query1231
    holo_map117 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 55 62 103 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3103 ordered_query3747 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    55 21 62 18 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3137 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 21 55 46 18 2 15 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query4175 ordered_query3731 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 55 21 46 103 3 16 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4209 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_05)

theorem coefficient_2063_1524 :
    rowColumnCheck integerGrams directData pair2063 1524 = true :=
  row_decoded_column integerGrams directData pair2063 pair1524 1524 pair_query1524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1524 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2063 pair1524 46 62 28 54 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2063.permutations
    pair_query1524.permutations (row_hnum_of_cached_queries integerGrams directData pair2063 pair1524 2063 1524 117 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2063
    pair_query1524 holo_map117 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 54 62 71 3 13 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3110 ordered_query3680 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    54 28 62 50 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3136 ordered_query1938 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 28 54 46 50 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4182 ordered_query3664 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 54 28 46 71 3 16 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4208 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_2063_1597 :
    rowColumnCheck integerGrams directData pair2063 1597 = true :=
  row_decoded_column integerGrams directData pair2063 pair1597 1597 pair_query1597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1597 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063 pair1597 46 62 30 52 0 0 0 0 0 pair_query2063.permutations pair_query1597.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2063 pair1597 2063 1597 117 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2063 pair_query1597 holo_map117 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    30 52 62 1 1 19 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3112 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0785 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 52 30 62 116 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3134 ordered_query2072 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 30 52 46 116 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4184 ordered_query3530
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 30 46 1 1 35 9 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4206 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1409 (by decide +kernel) )) scalar065_10)

theorem coefficient_2063_1736 :
    rowColumnCheck integerGrams directData pair2063 1736 = true :=
  row_decoded_column integerGrams directData pair2063 pair1736 1736 pair_query1736.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1736 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063
    pair1736 46 62 34 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2063.permutations pair_query1736.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2063 pair1736 2063 1736 117 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2063 pair_query1736
    holo_map117 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 53 62 5 2 16 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3116 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 53 34 62 112 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3135 ordered_query2340 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 34 53 46 112 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4188
    ordered_query3597 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 34 46 5 2 26 7 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4207 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735
    (by decide +kernel) )) scalar056_06)

theorem coefficient_2063_1762 :
    rowColumnCheck integerGrams directData pair2063 1762 = true :=
  row_decoded_column integerGrams directData pair2063 pair1762 1762 pair_query1762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063 pair1762 46 62 35 47 0 0 0 0 0 pair_query2063.permutations pair_query1762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2063 pair1762 2063 1762 117 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2063 pair_query1762 holo_map117 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    35 47 62 69 2 16 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3117 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 47 35 62 48 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3129 ordered_query2407 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 35 47 46 48 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4189 ordered_query3195
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 35 46 69 2 25 7 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4201 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )) scalar065_10)

theorem coefficient_2063_1797 :
    rowColumnCheck integerGrams directData pair2063 1797 = true :=
  row_decoded_column integerGrams directData pair2063 pair1797 1797 pair_query1797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1797 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2063 pair1797 46 62 36 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2063.permutations
    pair_query1797.permutations (row_hnum_of_cached_queries integerGrams directData pair2063 pair1797 2063 1797 117 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2063
    pair_query1797 holo_map117 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 51 62 65 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3118 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    51 36 62 52 3 17 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3133 ordered_query2474 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 51 46 52 3 9 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4190 ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 51 36 46 65 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4205 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) )) scalar056_02)

theorem coefficient_2063_1977 :
    rowColumnCheck integerGrams directData pair2063 1977 = true :=
  row_decoded_column integerGrams directData pair2063 pair1977 1977 pair_query1977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair1977 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063
    pair1977 46 62 42 66 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2063.permutations pair_query1977.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2063 pair1977 2063 1977 117 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2063 pair_query1977
    holo_map117 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 66 62 100 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3124 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 66 42 62 17 1 29 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3148 ordered_query2876 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 66 46 17 1 35 39 40 (-1) (-1) 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4196 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1439 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 66 42 46 100 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4220 ordered_query2860 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) )) scalar056_07)

theorem coefficient_2063_2063 :
    rowColumnCheck integerGrams directData pair2063 2063 = true :=
  row_decoded_column integerGrams directData pair2063 pair2063 2063 pair_query2063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2063 pair2063 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2063
    pair2063 46 62 46 62 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2063.permutations pair_query2063.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2063 pair2063 2063 2063 117 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2063 pair_query2063 holo_map117
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 62 62 0 0 46 62 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3128 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 62
    46 62 117 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3144 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 62 46 117 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4200 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 46 46 0 0 62 46 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4216 ordered_query3128 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4200 (by decide +kernel) )) scalar056_13)

theorem coefficient_2064_0782 :
    rowColumnCheck integerGrams directData pair2064 782 = true :=
  row_decoded_column integerGrams directData pair2064 pair0782 782 pair_query0782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair0782 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064 pair0782 46 63 12 56 0 0 0 0 0 pair_query2064.permutations pair_query0782.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2064 pair0782 2064 782 113 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2064 pair_query0782 holo_map113 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    12 56 63 97 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3094 ordered_query3815 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 56 12 63 16 1 39 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 56 46 16 1 16 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query3798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 56 12 46 97 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4277 ordered_query0850 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2064_1276 :
    rowColumnCheck integerGrams directData pair2064 1276 = true :=
  row_decoded_column integerGrams directData pair2064 pair1276 1276 pair_query1276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1276 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064
    pair1276 46 63 22 55 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2064.permutations pair_query1276.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2064 pair1276 2064 1276 113 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2064 pair_query1276
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 55 63 99 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3104 ordered_query3748 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    55 22 63 18 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3137 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22 55 46 18 2 16 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query4243 ordered_query3731 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 55 22 46 99 3 16 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4276 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_05)

theorem coefficient_2064_1562 :
    rowColumnCheck integerGrams directData pair2064 1562 = true :=
  row_decoded_column integerGrams directData pair2064 pair1562 1562 pair_query1562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1562 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2064 pair1562 46 63 29 54 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2064.permutations
    pair_query1562.permutations (row_hnum_of_cached_queries integerGrams directData pair2064 pair1562 2064 1562 113 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2064
    pair_query1562 holo_map113 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 54 63 67 3 13 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3111 ordered_query3681 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    54 29 63 50 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3136 ordered_query2006 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 29 54 46 50 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4250 ordered_query3664 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 54 29 46 67 3 16 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4275 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_2064_1598 :
    rowColumnCheck integerGrams directData pair2064 1598 = true :=
  row_decoded_column integerGrams directData pair2064 pair1598 1598 pair_query1598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064 pair1598 46 63 30 53 0 0 0 0 0 pair_query2064.permutations pair_query1598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2064 pair1598 2064 1598 113 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2064 pair_query1598 holo_map113 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    30 53 63 1 1 19 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3112 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0786 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 53 30 63 112 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3135 ordered_query2073 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 30 53 46 112 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4251 ordered_query3597
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 30 46 1 1 36 9 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4274 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1449 (by decide +kernel) )) scalar065_10)

theorem coefficient_2064_1735 :
    rowColumnCheck integerGrams directData pair2064 1735 = true :=
  row_decoded_column integerGrams directData pair2064 pair1735 1735 pair_query1735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1735 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2064 pair1735 46 63 34 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2064.permutations
    pair_query1735.permutations (row_hnum_of_cached_queries integerGrams directData pair2064 pair1735 2064 1735 113 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2064
    pair_query1735 holo_map113 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 52 63 5 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3116 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    52 34 63 116 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3134 ordered_query2341 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 34 52 46 116 3 10 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4255 ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 52 34 46 5 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4273 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) )) scalar056_02)

theorem coefficient_2064_1766 :
    rowColumnCheck integerGrams directData pair2064 1766 = true :=
  row_decoded_column integerGrams directData pair2064 pair1766 1766 pair_query1766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1766 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064
    pair1766 46 63 35 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2064.permutations pair_query1766.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2064 pair1766 2064 1766 113 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2064 pair_query1766
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 51 63 69 2 16 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3117 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    51 35 63 52 3 17 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3133 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 51 46 52 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4256 ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 51 35 46 69 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4272 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) )) scalar056_06)

theorem coefficient_2064_1793 :
    rowColumnCheck integerGrams directData pair2064 1793 = true :=
  row_decoded_column integerGrams directData pair2064 pair1793 1793 pair_query1793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair1793 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064 pair1793 46 63 36 47 0 0 0 0 0 pair_query2064.permutations pair_query1793.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2064 pair1793 2064 1793 113 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2064 pair_query1793 holo_map113 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    36 47 63 65 2 16 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3118 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 47 36 63 48 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3129 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36 47 46 48 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4257 ordered_query3195
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 36 46 65 2 25 7 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4268 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )) scalar065_10)

theorem coefficient_2064_2001 :
    rowColumnCheck integerGrams directData pair2064 2001 = true :=
  row_decoded_column integerGrams directData pair2064 pair2001 2001 pair_query2001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair2001 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064
    pair2001 46 63 43 66 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2064.permutations pair_query2001.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2064 pair2001 2064 2001 113 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2064 pair_query2001
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 66 63 96 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3125 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 66 43 63 17 1 29 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3148 ordered_query2944 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 66 46 17 1 36 39 40 (-1) (-1) 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4264 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 66 43 46 96 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4287 ordered_query2927 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) )) scalar056_07)

theorem coefficient_2064_2064 :
    rowColumnCheck integerGrams directData pair2064 2064 = true :=
  row_decoded_column integerGrams directData pair2064 pair2064 2064 pair_query2064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2064 pair2064 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2064
    pair2064 46 63 46 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2064.permutations pair_query2064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2064 pair2064 2064 2064 113 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2064 pair_query2064 holo_map113
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 63 63 0 0 46 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3128 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 63
    46 63 113 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3145 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 46 63 46 113 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4267 ordered_query4267 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 46 46 0 0 63 46 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query3128 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4267 (by decide +kernel) )) scalar056_13)

theorem coefficient_2065_0055 :
    rowColumnCheck integerGrams directData pair2065 55 = true :=
  row_decoded_column integerGrams directData pair2065 pair0055 55 pair_query0055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair0055 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2065 pair0055 46 64 0 55 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query2065.permutations
    pair_query0055.permutations (row_hnum_of_cached_queries integerGrams directData pair2065 pair0055 2065 55 51 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query2065
    pair_query0055 holo_map051 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 55 64 33 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query3082 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 55 0 64 18 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query3137 ordered_query0064 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 55 46 18 2 17 22 28 1 (-1) 12875701554952160401888931520
    (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4288 ordered_query3731 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 55 0 46 33 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query4343 ordered_query0046
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_2065_0992 :
    rowColumnCheck integerGrams directData pair2065 992 = true :=
  row_decoded_column integerGrams directData pair2065 pair0992 992 pair_query0992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair0992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065 pair0992 46 64 16 56 0 0 0 0 0 pair_query2065.permutations pair_query0992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2065 pair0992 2065 992 51 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query0992 holo_map051 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    16 56 64 35 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 16 64 16 1 39 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query1136 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 56 46 16 1 17 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query4304 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 56
    16 46 35 2 26 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4344 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2065_1312 :
    rowColumnCheck integerGrams directData pair2065 1312 = true :=
  row_decoded_column integerGrams directData pair2065 pair1312 1312 pair_query1312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1312 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1312 46 64 23 47 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query2065.permutations pair_query1312.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1312 2065 1312 51 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1312 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 23 47 64 3 2 19 20 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query3105 ordered_query3213 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 47
    23 64 48 2 25 8 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3129 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 47 46 48 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423
    IntegerQuarticData.mixed2 ordered_query4311 ordered_query3195 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 47 23 46 3 2 25 8 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4335 ordered_query1587 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_00)

theorem coefficient_2065_1356 :
    rowColumnCheck integerGrams directData pair2065 1356 = true :=
  row_decoded_column integerGrams directData pair2065 pair1356 1356 pair_query1356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1356 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1356 46 64 24 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1356.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1356 2065 1356 51 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1356 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 24 48 64 11 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3106 ordered_query3280 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 48 24 64 56 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3130 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 48 46 56 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4312
    ordered_query3262 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 48 24 46 11 3 17 5 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4336 ordered_query1654 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1399 :
    rowColumnCheck integerGrams directData pair2065 1399 = true :=
  row_decoded_column integerGrams directData pair2065 pair1399 1399 pair_query1399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1399 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1399 46 64 25 49 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1399.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1399 2065 1399 51 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1399 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 25 49 64 139 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3107 ordered_query3347 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 49 25 64 184 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3131 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 49 46 184 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4313
    ordered_query3329 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 49 25 46 139 3 17 5
    18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4337 ordered_query1721 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1441 :
    rowColumnCheck integerGrams directData pair2065 1441 = true :=
  row_decoded_column integerGrams directData pair2065 pair1441 1441 pair_query1441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1441 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1441 46 64 26 50 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1441.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1441 2065 1441 51 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1441 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 26 50 64 131 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3108 ordered_query3414 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 50 26 64 176 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3132 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 50 46 176 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4314
    ordered_query3396 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 50 26 46 131 3 17 5
    18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4338 ordered_query1788 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1482 :
    rowColumnCheck integerGrams directData pair2065 1482 = true :=
  row_decoded_column integerGrams directData pair2065 pair1482 1482 pair_query1482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1482 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1482 46 64 27 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1482.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1482 2065 1482 51 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1482 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 27 51 64 7 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3109 ordered_query3481 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 51 27 64 52 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3133 ordered_query1873 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 51 46 52 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4315
    ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 51 27 46 7 3 17 5 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4339 ordered_query1855 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1522 :
    rowColumnCheck integerGrams directData pair2065 1522 = true :=
  row_decoded_column integerGrams directData pair2065 pair1522 1522 pair_query1522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1522 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1522 46 64 28 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1522.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1522 2065 1522 51 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1522 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 52 64 71 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3110 ordered_query3548 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 52 28 64 116 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3134 ordered_query1940 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 28 52 46 116 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4316
    ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 52 28 46 71 3 17 5 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4340 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1561 :
    rowColumnCheck integerGrams directData pair2065 1561 = true :=
  row_decoded_column integerGrams directData pair2065 pair1561 1561 pair_query1561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1561 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair1561 46 64 29 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2065.permutations pair_query1561.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair1561 2065 1561 51 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1561 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 53 64 67 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3111 ordered_query3615 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 53 29 64 112 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3135 ordered_query2007 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 29 53 46 112 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4317
    ordered_query3597 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 53 29 46 67 3 17 5 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4341 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2065_1599 :
    rowColumnCheck integerGrams directData pair2065 1599 = true :=
  row_decoded_column integerGrams directData pair2065 pair1599 1599 pair_query1599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065 pair1599 46 64 30 54 0 0 0 0 0 pair_query2065.permutations pair_query1599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2065 pair1599 2065 1599 51 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1599 holo_map051 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 30 54 64 1 1 19 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3112 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 54 30 64 50 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3136 ordered_query2074 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 54 46 50 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4318 ordered_query3664
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 30 46 1 1 37 9 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4342 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489 (by decide +kernel) )) scalar065_10)

theorem coefficient_2065_1841 :
    rowColumnCheck integerGrams directData pair2065 1841 = true :=
  row_decoded_column integerGrams directData pair2065 pair1841 1841 pair_query1841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair1841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065 pair1841 46 64 37 65 0 0 0 0 0 pair_query2065.permutations pair_query1841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2065 pair1841 2065 1841 51 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query1841 holo_map051 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 37 65 64 32 1 17 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3119 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0709
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 65 37 64 19 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3147 ordered_query2543 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 65 46 19 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4325 ordered_query4401 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65
    37 46 32 1 39 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4353 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1567 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2065_2024 :
    rowColumnCheck integerGrams directData pair2065 2024 = true :=
  row_decoded_column integerGrams directData pair2065 pair2024 2024 pair_query2024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair2024 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2065 pair2024 46 64 44 66 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2065.permutations
    pair_query2024.permutations (row_hnum_of_cached_queries integerGrams directData pair2065 pair2024 2065 2024 51 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query2065
    pair_query2024 holo_map051 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 66 64 34 1 37 39 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3126 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 66 44 64 17 1 29 27 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3148 ordered_query3012
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 66 46 17 1 37 39 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4332 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 44 46 34 1 29 27 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4354
    ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1187 (by decide +kernel) )) scalar056_11)

theorem coefficient_2065_2037 :
    rowColumnCheck integerGrams directData pair2065 2037 = true :=
  row_decoded_column integerGrams directData pair2065 pair2037 2037 pair_query2037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair2037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065 pair2037 46 64 45 57 0 0 0 0 0 pair_query2065.permutations pair_query2037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2065 pair2037 2065 2037 51 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query2037 holo_map051 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 45 57 64 2 1 37 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 57 45 64 49 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3139 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 57 46 49 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4333 ordered_query3865
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 45 46 2 1 19 27 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4345 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) )) scalar065_10)

theorem coefficient_2065_2065 :
    rowColumnCheck integerGrams directData pair2065 2065 = true :=
  row_decoded_column integerGrams directData pair2065 pair2065 2065 pair_query2065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2065 pair2065 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2065
    pair2065 46 64 46 64 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2065.permutations pair_query2065.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2065 pair2065 2065 2065 51 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2065 pair_query2065 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 64 64 0 0 46 64 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3128 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 64
    46 64 51 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3146 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 46 64 46 51 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query4334 ordered_query4334 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 46 46 0 0 64 46 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4352 ordered_query3128 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4334 (by decide +kernel) )) scalar056_15)

theorem coefficient_2066_0054 :
    rowColumnCheck integerGrams directData pair2066 54 = true :=
  row_decoded_column integerGrams directData pair2066 pair0054 54 pair_query0054.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair0054 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066
    pair0054 46 65 0 54 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query2066.permutations pair_query0054.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2066 pair0054 2066 54 19 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query0054 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 54 65 33 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query3082 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 54
    0 65 50 2 27 0 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3136 ordered_query0065 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 54 46 50 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520
    IntegerQuarticData.mixed2 ordered_query4355 ordered_query3664 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 54 0 46 33 2 26 0 28 (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query4409 ordered_query0046 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) )) scalar056_04)

theorem coefficient_2066_0983 :
    rowColumnCheck integerGrams directData pair2066 983 = true :=
  row_decoded_column integerGrams directData pair2066 pair0983 983 pair_query0983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair0983 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair0983 46 65 16 47 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query2066.permutations
    pair_query0983.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair0983 2066 983 19 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query0983 holo_map019 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 16 47 65 35 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3098 ordered_query3214 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 47 16 65 48 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3129 ordered_query1137 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 47 46 48 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4371 ordered_query3195 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 47 16 46 35 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query4402 ordered_query1118
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_2066_1034 :
    rowColumnCheck integerGrams directData pair2066 1034 = true :=
  row_decoded_column integerGrams directData pair2066 pair1034 1034 pair_query1034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1034 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1034 46 65 17 48 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1034.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1034 2066 1034 19 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1034 holo_map019 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 17 48 65 43 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3099 ordered_query3281 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    48 17 65 56 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3130 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 48 46 56 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4372 ordered_query3262 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 48 17 46 43 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4403 ordered_query1185 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1084 :
    rowColumnCheck integerGrams directData pair2066 1084 = true :=
  row_decoded_column integerGrams directData pair2066 pair1084 1084 pair_query1084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1084 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1084 46 65 18 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1084.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1084 2066 1084 19 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1084 holo_map019 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 18 49 65 171 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3100 ordered_query3348 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    49 18 65 184 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3131 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 49 46 184 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4373 ordered_query3329 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 49 18 46 171 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4404 ordered_query1252 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1133 :
    rowColumnCheck integerGrams directData pair2066 1133 = true :=
  row_decoded_column integerGrams directData pair2066 pair1133 1133 pair_query1133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1133 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1133 46 65 19 50 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1133.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1133 2066 1133 19 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1133 holo_map019 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 19 50 65 163 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3101 ordered_query3415 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    50 19 65 176 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3132 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 50 46 176 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4374 ordered_query3396 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 50 19 46 163 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4405 ordered_query1319 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1181 :
    rowColumnCheck integerGrams directData pair2066 1181 = true :=
  row_decoded_column integerGrams directData pair2066 pair1181 1181 pair_query1181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1181 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1181 46 65 20 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1181.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1181 2066 1181 19 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1181 holo_map019 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 20 51 65 39 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3102 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    51 20 65 52 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3133 ordered_query1405 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 51 46 52 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4375 ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 51 20 46 39 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4406 ordered_query1386 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1228 :
    rowColumnCheck integerGrams directData pair2066 1228 = true :=
  row_decoded_column integerGrams directData pair2066 pair1228 1228 pair_query1228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1228 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1228 46 65 21 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1228.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1228 2066 1228 19 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1228 holo_map019 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 52 65 103 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3103 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    52 21 65 116 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3134 ordered_query1472 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 21 52 46 116 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4376 ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 52 21 46 103 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4407 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1274 :
    rowColumnCheck integerGrams directData pair2066 1274 = true :=
  row_decoded_column integerGrams directData pair2066 pair1274 1274 pair_query1274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1274 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2066 pair1274 46 65 22 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2066.permutations
    pair_query1274.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair1274 2066 1274 19 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2066
    pair_query1274 holo_map019 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 53 65 99 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3104 ordered_query3616 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    53 22 65 112 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3135 ordered_query1539 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 22 53 46 112 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4377 ordered_query3597 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 53 22 46 99 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4408 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_2066_1321 :
    rowColumnCheck integerGrams directData pair2066 1321 = true :=
  row_decoded_column integerGrams directData pair2066 pair1321 1321 pair_query1321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066 pair1321 46 65 23 56 0 0 0 0 0 pair_query2066.permutations pair_query1321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2066 pair1321 2066 1321 19 2 13 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query1321 holo_map019 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 23 56 65 3 2 19 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3105 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 56 23 65 16 1 39 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 56 46 16 1 18 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query3798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 23 46 3 2 26 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4411 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_2066_1600 :
    rowColumnCheck integerGrams directData pair2066 1600 = true :=
  row_decoded_column integerGrams directData pair2066 pair1600 1600 pair_query1600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066 pair1600 46 65 30 55 0 0 0 0 0 pair_query2066.permutations pair_query1600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2066 pair1600 2066 1600 19 2 13 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query1600 holo_map019 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 30 55 65 1 1 19 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3112 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0788 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 55 30 65 18 2 27 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3137 ordered_query2075 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 55 46 18 2 18 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4385 ordered_query3731
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 30 46 1 1 38 9 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4410 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1529 (by decide +kernel) )) scalar065_10)

theorem coefficient_2066_1840 :
    rowColumnCheck integerGrams directData pair2066 1840 = true :=
  row_decoded_column integerGrams directData pair2066 pair1840 1840 pair_query1840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair1840 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066 pair1840 46 65 37 64 0 0 0 0 0 pair_query2066.permutations pair_query1840.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2066 pair1840 2066 1840 19 2 13 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query1840 holo_map019 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 46 37 64 65 32 1 17 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3119 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0719
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 64 37 65 51 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3146 ordered_query2544 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 64 46 51 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query4392 ordered_query4334 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64
    37 46 32 1 29 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4419 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1167 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2066_2015 :
    rowColumnCheck integerGrams directData pair2066 2015 = true :=
  row_decoded_column integerGrams directData pair2066 pair2015 2015 pair_query2015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair2015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066 pair2015 46 65 44 57 0 0 0 0 0 pair_query2066.permutations pair_query2015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2066 pair2015 2066 2015 19 2 13 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query2015 holo_map019 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 46 44 57 65 34 1 37 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1489
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 57 44 65 49 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3139 ordered_query3013 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 57 46 49 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4399 ordered_query3865 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57
    44 46 34 1 19 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4412 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0787 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_2066_2046 :
    rowColumnCheck integerGrams directData pair2066 2046 = true :=
  row_decoded_column integerGrams directData pair2066 pair2046 2046 pair_query2046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair2046 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2066 pair2046 46 65 45 66 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2066.permutations
    pair_query2046.permutations (row_hnum_of_cached_queries integerGrams directData pair2066 pair2046 2066 2046 19 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query2066 pair_query2046 holo_map019 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 66 65 2 1 37 39 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3127 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 66 45 65 17 1 29 28 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3148 ordered_query3080
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 66 46 17 1 38 39 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4400 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 45 46 2 1 29 27 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4421
    ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1187 (by decide +kernel) )) scalar056_11)

theorem coefficient_2066_2066 :
    rowColumnCheck integerGrams directData pair2066 2066 = true :=
  row_decoded_column integerGrams directData pair2066 pair2066 2066 pair_query2066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2066 pair2066 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2066
    pair2066 46 65 46 65 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2066.permutations pair_query2066.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2066 pair2066 2066 2066 19 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2066 pair_query2066 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 65 65 0 0 46 65 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3128 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 65
    46 65 19 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3147 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46 65 46 19 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query4401 ordered_query4401 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 46 46 0 0 65 46 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4420 ordered_query3128 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4401 (by decide +kernel) )) scalar056_15)

theorem coefficient_2067_0047 :
    rowColumnCheck integerGrams directData pair2067 47 = true :=
  row_decoded_column integerGrams directData pair2067 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0047 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0047 46 66 0 47 0 0 0 0 0 pair_query2067.permutations pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0047 2067 47 17 1 19 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    0 47 66 33 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3082 ordered_query3215 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 47 0 66 48 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3129 ordered_query0066 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 47 46 48 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4422 ordered_query3195
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 0 46 33 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4469 ordered_query0046 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0114 :
    rowColumnCheck integerGrams directData pair2067 114 = true :=
  row_decoded_column integerGrams directData pair2067 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0114 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0114 46 66 1 48 0 0 0 0 0 pair_query2067.permutations pair_query0114.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0114 2067 114 17 1 19 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0114 holo_map017 holo_dim1 holo_nums1 entry_holo1_0381 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    1 48 66 41 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3083 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 48 1 66 56 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3130 ordered_query0133 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 48 46 56 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4423 ordered_query3262
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 48 1 46 41 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4470 ordered_query0113 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0180 :
    rowColumnCheck integerGrams directData pair2067 180 = true :=
  row_decoded_column integerGrams directData pair2067 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0180 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0180 46 66 2 49 0 0 0 0 0 pair_query2067.permutations pair_query0180.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0180 2067 180 17 1 19 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0180 holo_map017 holo_dim1 holo_nums1 entry_holo1_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    2 49 66 169 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3084 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 49 2 66 184 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3131 ordered_query0200 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 49 46 184 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4424 ordered_query3329
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 49 2 46 169 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4471 ordered_query0180 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0245 :
    rowColumnCheck integerGrams directData pair2067 245 = true :=
  row_decoded_column integerGrams directData pair2067 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0245 46 66 3 50 0 0 0 0 0 pair_query2067.permutations pair_query0245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0245 2067 245 17 1 19 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0245 holo_map017 holo_dim1 holo_nums1 entry_holo1_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    3 50 66 161 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3085 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 50 3 66 176 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3132 ordered_query0267 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 50 46 176 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4425 ordered_query3396
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 50 3 46 161 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4472 ordered_query0247 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0309 :
    rowColumnCheck integerGrams directData pair2067 309 = true :=
  row_decoded_column integerGrams directData pair2067 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0309 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0309 46 66 4 51 0 0 0 0 0 pair_query2067.permutations pair_query0309.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0309 2067 309 17 1 19 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0309 holo_map017 holo_dim1 holo_nums1 entry_holo1_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    4 51 66 37 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3086 ordered_query3483 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 51 4 66 52 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3133 ordered_query0334 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 51 46 52 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4426 ordered_query3463
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 51 4 46 37 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4473 ordered_query0314 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0552 :
    rowColumnCheck integerGrams directData pair2067 552 = true :=
  row_decoded_column integerGrams directData pair2067 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0552 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0552 46 66 8 52 0 0 0 0 0 pair_query2067.permutations pair_query0552.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0552 2067 552 17 1 19 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0552 holo_map017 holo_dim1 holo_nums1 entry_holo1_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    8 52 66 101 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3090 ordered_query3550 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 52 8 66 116 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3134 ordered_query0602 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 8 52 46 116 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4430 ordered_query3530
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 52 8 46 101 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4474 ordered_query0582 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0779 :
    rowColumnCheck integerGrams directData pair2067 779 = true :=
  row_decoded_column integerGrams directData pair2067 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0779 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0779 46 66 12 53 0 0 0 0 0 pair_query2067.permutations pair_query0779.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0779 2067 779 17 1 19 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0779 holo_map017 holo_dim1 holo_nums1 entry_holo1_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    12 53 66 97 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3094 ordered_query3617 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 53 12 66 112 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3135 ordered_query0870 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 12 53 46 112 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4434 ordered_query3597
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 53 12 46 97 3 17 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4475 ordered_query0850 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_0990 :
    rowColumnCheck integerGrams directData pair2067 990 = true :=
  row_decoded_column integerGrams directData pair2067 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0990 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair0990 46 66 16 54 0 0 0 0 0 pair_query2067.permutations pair_query0990.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair0990 2067 990 17 1 19 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0990 holo_map017 holo_dim1 holo_nums1 entry_holo1_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    16 54 66 35 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 54 16 66 50 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3136 ordered_query1138 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 54 46 50 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query4438 ordered_query3664 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 54
    16 46 35 2 27 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4476 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2067_1320 :
    rowColumnCheck integerGrams directData pair2067 1320 = true :=
  row_decoded_column integerGrams directData pair2067 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1320 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair1320 46 66 23 55 0 0 0 0 0 pair_query2067.permutations pair_query1320.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair1320 2067 1320 17 1 19 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1320 holo_map017 holo_dim1 holo_nums1 entry_holo1_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 23 55 66 3 2 19 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3105 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 55 23 66 18 2 27 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3137 ordered_query1607 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 55 46 18 2 19 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4445 ordered_query3731
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 55 23 46 3 2 27 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4477 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_1601 :
    rowColumnCheck integerGrams directData pair2067 1601 = true :=
  row_decoded_column integerGrams directData pair2067 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1601 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067 pair1601 46 66 30 56 0 0 0 0 0 pair_query2067.permutations pair_query1601.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2067 pair1601 2067 1601 17 1 19 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1601 holo_map017 holo_dim1 holo_nums1 entry_holo1_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    46 30 56 66 1 1 19 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3112 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0789 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 56 30 66 16 1 39 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 56 46 16 1 19 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4452 ordered_query3798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0789 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 30 46 1 1 39 9 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1569 (by decide +kernel) )) scalar065_10)

theorem coefficient_2067_1833 :
    rowColumnCheck integerGrams directData pair2067 1833 = true :=
  row_decoded_column integerGrams directData pair2067 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1833 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1833 46 66 37 57 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2067.permutations
    pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1833 2067 1833 17 1 19 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 57 66 32 1 17 9 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3119 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0689 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 57 37 66 49 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3139 ordered_query2545
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 57 46 49 2 25 24 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query4459 ordered_query3865 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57 37 46 32 1 19 7 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query4479
    ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0767 (by decide +kernel) )) scalar065_11)

theorem coefficient_2067_1863 :
    rowColumnCheck integerGrams directData pair2067 1863 = true :=
  row_decoded_column integerGrams directData pair2067 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1863 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1863 46 66 38 58 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1863 2067 1863 17 1 19 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 38 58 66 40 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3120 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 58 38 66 57 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3140 ordered_query2612
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 38 58 46 57 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4460 ordered_query3932 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58 38 46 40 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4480
    ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_1892 :
    rowColumnCheck integerGrams directData pair2067 1892 = true :=
  row_decoded_column integerGrams directData pair2067 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1892 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1892 46 66 39 59 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1892 2067 1892 17 1 19 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 39 59 66 168 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3121 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 59 39 66 185 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3141 ordered_query2679
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 39 59 46 185 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4461 ordered_query3999 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 39 46 168 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4481
    ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_1920 :
    rowColumnCheck integerGrams directData pair2067 1920 = true :=
  row_decoded_column integerGrams directData pair2067 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1920 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1920 46 66 40 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1920 2067 1920 17 1 19 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 40 60 66 160 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3122 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 60 40 66 177 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3142 ordered_query2746
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 60 46 177 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4462 ordered_query4066 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60 40 46 160 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4482
    ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_1947 :
    rowColumnCheck integerGrams directData pair2067 1947 = true :=
  row_decoded_column integerGrams directData pair2067 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1947 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1947 46 66 41 61 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1947 2067 1947 17 1 19 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 61 66 36 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3123 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 61 41 66 53 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3143 ordered_query2813
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 41 61 46 53 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4463 ordered_query4133 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 61 41 46 36 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4483
    ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_1973 :
    rowColumnCheck integerGrams directData pair2067 1973 = true :=
  row_decoded_column integerGrams directData pair2067 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1973 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1973 46 66 42 62 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1973 2067 1973 17 1 19 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 62 66 100 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3124 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 62 42 66 117 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3144 ordered_query2880
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 42 62 46 117 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4464 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 62 42 46 100 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4484
    ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_1998 :
    rowColumnCheck integerGrams directData pair2067 1998 = true :=
  row_decoded_column integerGrams directData pair2067 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1998 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair1998 46 66 43 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2067.permutations
    pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair1998 2067 1998 17 1 19 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2067 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 63 66 96 2 14 7 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3125 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 63 43 66 113 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3145 ordered_query2947
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 43 63 46 113 3 17 16 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4465 ordered_query4267 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 63 43 46 96 2 16 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4485
    ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0453 (by decide +kernel) )) scalar065_12)

theorem coefficient_2067_2022 :
    rowColumnCheck integerGrams directData pair2067 2022 = true :=
  row_decoded_column integerGrams directData pair2067 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2022 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair2022 46 66 44 64 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2067.permutations
    pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair2022 2067 2022 17 1 19 17 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2067
    pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 64 66 34 1 37 29 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3126 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 64 44 66 51 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3146 ordered_query3014 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 44 64 46 51 2 27 26 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4466 ordered_query4334 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 64 44 46 34 1 39 27 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4486 ordered_query2994
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1587 (by decide +kernel) )) scalar065_13)

theorem coefficient_2067_2045 :
    rowColumnCheck integerGrams directData pair2067 2045 = true :=
  row_decoded_column integerGrams directData pair2067 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2045 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2067 pair2045 46 66 45 65 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2067.permutations
    pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData pair2067 pair2045 2067 2045 17 1 19 18 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2067
    pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 65 66 2 1 37 29 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3127 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 65 45 66 19 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3147 ordered_query3081 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 45 65 46 19 2 27 26 28 (-1) (-1) (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4467 ordered_query4401 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 65 45 46 2 1 39 27 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4487 ordered_query3061
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1587 (by decide +kernel) )) scalar065_13)

theorem coefficient_2067_2067 :
    rowColumnCheck integerGrams directData pair2067 2067 = true :=
  row_decoded_column integerGrams directData pair2067 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2067 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2067
    pair2067 46 66 46 66 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2067.permutations pair_query2067.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2067 pair2067 2067 2067 17 1 19 19 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2067 pair_query2067 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 66 66 0 0 46 66 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3128 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66
    46 66 17 1 29 29 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3148 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 66 46 17 1 39 39 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1599 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 46 46 0 0 66 46 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4488 ordered_query3128 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4468 (by decide +kernel) )) scalar065_14)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
