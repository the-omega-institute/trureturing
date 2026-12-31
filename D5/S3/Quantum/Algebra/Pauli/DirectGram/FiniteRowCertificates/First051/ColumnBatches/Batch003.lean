/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch003.coefficient_2154_2181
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2154_2181 :
    rowColumnCheck integerGrams directData pair2154 2181 = true :=
  row_decoded_column integerGrams directData pair2154 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2154 pair2181 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2154 pair2181 51 63 53 61 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2154.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair2154 pair2181 2154 2181 69 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query2154 pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 61 63 68 1 28 29 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3470 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 61 53 63 1 1 24 26 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3478 ordered_query3614
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 61 51 1 1 36 34 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4274 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 53 51 68 1 39 38 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4282
    ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1598 (by decide +kernel) )) scalar056_11)

theorem coefficient_2155_0302 :
    rowColumnCheck integerGrams directData pair2155 302 = true :=
  row_decoded_column integerGrams directData pair2155 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair0302 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155 pair0302 51 64 4 44 0 0 0 0 0 pair_query2155.permutations pair_query0302.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2155 pair0302 2155 302 7 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2155 pair_query0302 holo_map007 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 44
    64 17 1 14 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 44 4 64 22 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3461 ordered_query0332 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 44 51 22 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4292 ordered_query2999
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 4 51 17 1 37 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4332 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1484 (by decide +kernel) )) scalar065_10)

theorem coefficient_2155_0977 :
    rowColumnCheck integerGrams directData pair2155 977 = true :=
  row_decoded_column integerGrams directData pair2155 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair0977 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155 pair0977 51 64 16 41 0 0 0 0 0 pair_query2155.permutations pair_query0977.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2155 pair0977 2155 977 7 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2155 pair_query0977 holo_map007 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 16 41
    64 23 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 41 16 64 16 1 24 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0967 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 41 51 16 1 17 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4304 ordered_query2798 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 16 51 23 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query4329 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2155_1167 :
    rowColumnCheck integerGrams directData pair2155 1167 = true :=
  row_decoded_column integerGrams directData pair2155 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair1167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155 pair1167 51 64 20 37 0 0 0 0 0 pair_query2155.permutations pair_query1167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2155 pair1167 2155 1167 7 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2155 pair_query1167 holo_map007 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20
    37 64 19 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3437 ordered_query2543 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 20 64 20 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 37 51 20 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4308 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 20 51 19 2 25 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4325 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_2155_1219 :
    rowColumnCheck integerGrams directData pair2155 1219 = true :=
  row_decoded_column integerGrams directData pair2155 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair1219 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2155 pair1219 51 64 21 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2155.permutations
    pair_query1219.permutations (row_hnum_of_cached_queries integerGrams directData pair2155 pair1219 2155 1219 7 3 7 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2155
    pair_query1219 holo_map007 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 43 64 83 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3438 ordered_query2945 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 21 64 84 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query1471
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 43 51 84 2 14 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4309 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 21 51 83 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4331
    ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2155_1263 :
    rowColumnCheck integerGrams directData pair2155 1263 = true :=
  row_decoded_column integerGrams directData pair2155 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair1263 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155
    pair1263 51 64 22 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2155.permutations pair_query1263.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2155 pair1263 2155 1263 7 3 7 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2155 pair_query1263 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 42 64 87 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3439 ordered_query2878 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 22 64 80 2 23 5 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 42 51 80 2 14 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4310
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 22 51 87 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4330 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2155_1477 :
    rowColumnCheck integerGrams directData pair2155 1477 = true :=
  row_decoded_column integerGrams directData pair2155 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair1477 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155
    pair1477 51 64 27 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2155.permutations pair_query1477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2155 pair1477 2155 1477 7 3 7 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2155 pair_query1477 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 46 64 51 2 14 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3444 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46
    27 64 52 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3463 ordered_query1873 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 46 51 52 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4315 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 46 27 51 51 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4334 ordered_query1860 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_06)

theorem coefficient_2155_1728 :
    rowColumnCheck integerGrams directData pair2155 1728 = true :=
  row_decoded_column integerGrams directData pair2155 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair1728 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2155 pair1728 51 64 34 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2155.permutations
    pair_query1728.permutations (row_hnum_of_cached_queries integerGrams directData pair2155 pair1728 2155 1728 7 3 7 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2155
    pair_query1728 holo_map007 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 45 64 49 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3451 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 45 34 64 54 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3462 ordered_query2342 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 34 45 51 54 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4322 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 45 34 51 49 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4333 ordered_query2329
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) )) scalar056_02)

theorem coefficient_2155_2155 :
    rowColumnCheck integerGrams directData pair2155 2155 = true :=
  row_decoded_column integerGrams directData pair2155 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair2155 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155
    pair2155 51 64 51 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2155.permutations pair_query2155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2155 pair2155 2155 2155 7 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2155 pair_query2155 holo_map007 holo_dim3
    holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 64 64 0 0 51 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 64 51 64 7 3 14 14 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3481 ordered_query3481 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 51 64 51 7 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4339 ordered_query4339
    mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 51 51 0 0 64 51 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4339 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_2155_2194 :
    rowColumnCheck integerGrams directData pair2155 2194 = true :=
  row_decoded_column integerGrams directData pair2155 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2155 pair2194 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2155
    pair2194 51 64 54 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2155.permutations pair_query2194.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2155 pair2194 2155 2194 7 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2155 pair_query2194 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 61 64 6 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3471 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 54 64 1 1 24 27 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 61 51 1 1 37 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4342
    ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 54 51 6 2 16 15 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4349 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2156_0303 :
    rowColumnCheck integerGrams directData pair2156 303 = true :=
  row_decoded_column integerGrams directData pair2156 pair0303 303 pair_query0303.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair0303 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156 pair0303 51 65 4 45 0 0 0 0 0 pair_query2156.permutations pair_query0303.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2156 pair0303 2156 303 39 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2156 pair_query0303 holo_map039 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 45
    65 17 1 14 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0588 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 45 4 65 54 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3462 ordered_query0333 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 4 45 51 54 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4359 ordered_query3066
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 4 51 17 1 38 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4400 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1524 (by decide +kernel) )) scalar065_10)

theorem coefficient_2156_1176 :
    rowColumnCheck integerGrams directData pair2156 1176 = true :=
  row_decoded_column integerGrams directData pair2156 pair1176 1176 pair_query1176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1176 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2156 pair1176 51 65 20 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2156.permutations
    pair_query1176.permutations (row_hnum_of_cached_queries integerGrams directData pair2156 pair1176 2156 1176 39 3 7 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2156
    pair_query1176 holo_map039 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 46 65 19 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3437 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 46 20 65 52 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3463 ordered_query1405 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 46 51 52 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4375 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 46 20 51 19 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4401 ordered_query1391
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_02)

theorem coefficient_2156_1306 :
    rowColumnCheck integerGrams directData pair2156 1306 = true :=
  row_decoded_column integerGrams directData pair2156 pair1306 1306 pair_query1306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1306 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156 pair1306 51 65 23 41 0 0 0 0 0 pair_query2156.permutations pair_query1306.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2156 pair1306 2156 1306 39 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2156 pair_query1306 holo_map039 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23
    41 65 55 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 23 65 16 1 24 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0968 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 41 51 16 1 18 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 23 51 55 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4396 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2156_1468 :
    rowColumnCheck integerGrams directData pair2156 1468 = true :=
  row_decoded_column integerGrams directData pair2156 pair1468 1468 pair_query1468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1468 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156 pair1468 51 65 27 37 0 0 0 0 0 pair_query2156.permutations pair_query1468.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2156 pair1468 2156 1468 39 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2156 pair_query1468 holo_map039 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27
    37 65 51 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3444 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 27 65 20 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 37 51 20 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4382 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 27 51 51 2 25 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4392 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_2156_1513 :
    rowColumnCheck integerGrams directData pair2156 1513 = true :=
  row_decoded_column integerGrams directData pair2156 pair1513 1513 pair_query1513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1513 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2156 pair1513 51 65 28 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2156.permutations
    pair_query1513.permutations (row_hnum_of_cached_queries integerGrams directData pair2156 pair1513 2156 1513 39 3 7 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2156
    pair_query1513 holo_map039 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 43 65 115 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3445 ordered_query2946 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 28 65 84 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query1941
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 43 51 84 2 15 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4383 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 43 28 51 115 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query4398 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2156_1550 :
    rowColumnCheck integerGrams directData pair2156 1550 = true :=
  row_decoded_column integerGrams directData pair2156 pair1550 1550 pair_query1550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1550 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156
    pair1550 51 65 29 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2156.permutations pair_query1550.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2156 pair1550 2156 1550 39 3 7 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2156 pair_query1550 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 42 65 119 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3446 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 29 65 80 2 23 6 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 42 51 80 2 15 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4384
    ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 29 51 119 3 17 4
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4397 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2156_1727 :
    rowColumnCheck integerGrams directData pair2156 1727 = true :=
  row_decoded_column integerGrams directData pair2156 pair1727 1727 pair_query1727.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair1727 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156
    pair1727 51 65 34 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2156.permutations pair_query1727.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2156 pair1727 2156 1727 39 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2156 pair_query1727 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 44 65 49 2 14 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3451 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 44
    34 65 22 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3461 ordered_query2343 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 44 51 22 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4389 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 44 34 51 49 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399 ordered_query2329 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) )) scalar056_06)

theorem coefficient_2156_2156 :
    rowColumnCheck integerGrams directData pair2156 2156 = true :=
  row_decoded_column integerGrams directData pair2156 pair2156 2156 pair_query2156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair2156 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156
    pair2156 51 65 51 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2156.permutations pair_query2156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2156 pair2156 2156 2156 39 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2156 pair_query2156 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 65 65 0 0 51 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 65
    51 65 39 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3482 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 51 65 51 39 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4406
    ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 51 51 0 0 65 51 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4406 (by decide +kernel) )) scalar056_13)

theorem coefficient_2156_2206 :
    rowColumnCheck integerGrams directData pair2156 2206 = true :=
  row_decoded_column integerGrams directData pair2156 pair2206 2206 pair_query2206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2156 pair2206 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2156
    pair2206 51 65 55 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2156.permutations pair_query2206.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2156 pair2206 2156 2206 39 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2156 pair_query2206 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 61 65 38 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3472 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 55 65 1 1 24 28 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0988 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 61 51 1 1 38 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4410
    ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 55 51 38 2 16 15
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4416 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2157_0304 :
    rowColumnCheck integerGrams directData pair2157 304 = true :=
  row_decoded_column integerGrams directData pair2157 pair0304 304 pair_query0304.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair0304 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157 pair0304 51 66 4 46 0 0 0 0 0 pair_query2157.permutations pair_query0304.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2157 pair0304 2157 304 37 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2157 pair_query0304 holo_map037 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 46
    66 17 1 14 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0589 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 46 4 66 52 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3463 ordered_query0334 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 46 51 52 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4426 ordered_query3133
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 4 51 17 1 39 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1564 (by decide +kernel) )) scalar065_10)

theorem coefficient_2157_1175 :
    rowColumnCheck integerGrams directData pair2157 1175 = true :=
  row_decoded_column integerGrams directData pair2157 pair1175 1175 pair_query1175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1175 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157
    pair1175 51 66 20 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2157.permutations pair_query1175.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2157 pair1175 2157 1175 37 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2157 pair_query1175 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 45 66 19 2 14 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3437 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45
    20 66 54 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3462 ordered_query1406 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 20 45 51 54 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4442 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 45 20 51 19 2 27 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4467 ordered_query1391 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) )) scalar056_06)

theorem coefficient_2157_1475 :
    rowColumnCheck integerGrams directData pair2157 1475 = true :=
  row_decoded_column integerGrams directData pair2157 pair1475 1475 pair_query1475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1475 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2157 pair1475 51 66 27 44 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2157.permutations
    pair_query1475.permutations (row_hnum_of_cached_queries integerGrams directData pair2157 pair1475 2157 1475 37 3 7 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2157
    pair_query1475 holo_map037 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 44 66 51 2 14 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3444 ordered_query3014 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 44 27 66 22 3 14 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3461 ordered_query1875 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 27 44 51 22 3 13 17 18 1 (-1) 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4449 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 44 27 51 51 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4466 ordered_query1860
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) )) scalar056_02)

theorem coefficient_2157_1586 :
    rowColumnCheck integerGrams directData pair2157 1586 = true :=
  row_decoded_column integerGrams directData pair2157 pair1586 1586 pair_query1586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1586 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157 pair1586 51 66 30 41 0 0 0 0 0 pair_query2157.permutations pair_query1586.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2157 pair1586 2157 1586 37 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2157 pair_query1586 holo_map037 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30
    41 66 53 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query2813 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 30 66 16 1 24 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0969 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 41 51 16 1 19 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4452 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0794 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 41 30 51 53 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4463 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2157_1720 :
    rowColumnCheck integerGrams directData pair2157 1720 = true :=
  row_decoded_column integerGrams directData pair2157 pair1720 1720 pair_query1720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1720 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157 pair1720 51 66 34 37 0 0 0 0 0 pair_query2157.permutations pair_query1720.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2157 pair1720 2157 1720 37 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2157 pair_query1720 holo_map037 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34
    37 66 49 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3451 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 37 34 66 20 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 37 51 20 2 16 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4456 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 34 51 49 2 25 5 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4459 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_2157_1758 :
    rowColumnCheck integerGrams directData pair2157 1758 = true :=
  row_decoded_column integerGrams directData pair2157 pair1758 1758 pair_query1758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1758 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2157 pair1758 51 66 35 43 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2157.permutations
    pair_query1758.permutations (row_hnum_of_cached_queries integerGrams directData pair2157 pair1758 2157 1758 37 3 7 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2157
    pair_query1758 holo_map037 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 43 66 113 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3452 ordered_query2947 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 43 35 66 84 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query2411
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 43 51 84 2 16 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4457 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 43 35 51 113 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query4465 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2157_1788 :
    rowColumnCheck integerGrams directData pair2157 1788 = true :=
  row_decoded_column integerGrams directData pair2157 pair1788 1788 pair_query1788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair1788 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157
    pair1788 51 66 36 42 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2157.permutations pair_query1788.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2157 pair1788 2157 1788 37 3 7 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2157 pair_query1788 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 42 66 117 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3453 ordered_query2880 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42
    36 66 80 2 23 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3459 ordered_query2478 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 36 42 51 80 2 16 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query4458 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 42 36 51 117 3 17 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4464 ordered_query2463 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_05)

theorem coefficient_2157_2157 :
    rowColumnCheck integerGrams directData pair2157 2157 = true :=
  row_decoded_column integerGrams directData pair2157 pair2157 2157 pair_query2157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair2157 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157
    pair2157 51 66 51 66 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2157.permutations pair_query2157.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2157 pair2157 2157 2157 37 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2157 pair_query2157 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 66 66 0 0 51 66 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 66
    51 66 37 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3483 ordered_query3483 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 51 66 51 37 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4473 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 51 51 0 0 66 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4488 ordered_query3468 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4473 (by decide +kernel) )) scalar056_13)

theorem coefficient_2157_2217 :
    rowColumnCheck integerGrams directData pair2157 2217 = true :=
  row_decoded_column integerGrams directData pair2157 pair2217 2217 pair_query2217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2157 pair2217 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2157
    pair2217 51 66 56 61 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2157.permutations pair_query2217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2157 pair2217 2157 2217 37 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2157 pair_query2217 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 61 66 36 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3473 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61
    56 66 1 1 24 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3478 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0989 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 61 51 1 1 39 34 40 1 1 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1594 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 61 56 51 36 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4483 ordered_query3803 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) )) scalar056_07)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
