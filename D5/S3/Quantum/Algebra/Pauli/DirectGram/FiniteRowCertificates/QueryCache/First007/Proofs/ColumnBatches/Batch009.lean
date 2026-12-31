/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch009.coefficient_0503_0891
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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

theorem coefficient_0503_0891 :
    rowColumnCheck integerGrams directData pair0503 891 = true :=
  row_decoded_column integerGrams directData pair0503 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0891 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0503 pair0891 7 62 14 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0503.permutations
    pair_query0891.permutations (row_hnum_of_cached_queries integerGrams directData pair0503 pair0891 503 891 208 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0503
    pair_query0891 holo_map208 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 58 62 76 2 23 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    58 14 62 156 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0527 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 58 7 156 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4168
    ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 14 7 76 2 16 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4212 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0503_0942 :
    rowColumnCheck integerGrams directData pair0503 942 = true :=
  row_decoded_column integerGrams directData pair0503 pair0942 942 pair_query0942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0942 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503 pair0942 7 62 15 57 0 0 0 0 0 pair_query0503.permutations pair_query0942.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0503 pair0942 503 942 208 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0942 holo_map208 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15
    57 62 68 1 23 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0929 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 57 15 62 148 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 57 7 148 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4169 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 15 7 68 1 19 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4211 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0793 (by decide +kernel) )) scalar065_10)

theorem coefficient_0503_1913 :
    rowColumnCheck integerGrams directData pair0503 1913 = true :=
  row_decoded_column integerGrams directData pair0503 pair1913 1913 pair_query1913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair1913 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503
    pair1913 7 62 40 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0503.permutations pair_query1913.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0503 pair1913 503 1913 208 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0503 pair_query1913
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 53 62 5 2 4 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0509 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 53 40 62 213 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0522 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 53 7 213 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4194 ordered_query3558
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 40 7 5 2 26 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4207 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) )) scalar056_06)

theorem coefficient_0503_1985 :
    rowColumnCheck integerGrams directData pair0503 1985 = true :=
  row_decoded_column integerGrams directData pair0503 pair1985 1985 pair_query1985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair1985 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0503 pair1985 7 62 43 50 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0503.permutations
    pair_query1985.permutations (row_hnum_of_cached_queries integerGrams directData pair0503 pair1985 503 1985 208 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0503
    pair_query1985 holo_map208 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 50 62 197 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0512 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    50 43 62 21 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0519 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 50 7 21 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4197
    ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 43 7 197 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4204 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0504_0257 :
    rowColumnCheck integerGrams directData pair0504 257 = true :=
  row_decoded_column integerGrams directData pair0504 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504 pair0257 7 63 3 62 0 0 0 0 0 pair_query0504.permutations pair_query0257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0504 pair0257 504 257 212 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0257 holo_map212 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    62 63 4 1 13 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 62 3 63 208 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0531 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 62 7 208 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4224 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 3 7 4 1 39 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_0504_0504 :
    rowColumnCheck integerGrams directData pair0504 504 = true :=
  row_decoded_column integerGrams directData pair0504 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0504 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504
    pair0504 7 63 7 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0504.permutations pair_query0504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0504 pair0504 504 504 212 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0504 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 63 63 0 0 7 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 63 7
    63 212 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0532 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 63 7 212 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4228
    ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 7 7 0 0 63 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4228 (by decide +kernel) )) scalar056_13)

theorem coefficient_0504_0560 :
    rowColumnCheck integerGrams directData pair0504 560 = true :=
  row_decoded_column integerGrams directData pair0504 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0560 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504 pair0560 7 63 8 60 0 0 0 0 0 pair_query0504.permutations pair_query0560.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0504 pair0560 504 560 212 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0560 holo_map212 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8
    60 63 192 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 8 63 20 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 60 7 20 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 8 7 192 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4281 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0504_0617 :
    rowColumnCheck integerGrams directData pair0504 617 = true :=
  row_decoded_column integerGrams directData pair0504 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0617 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0504 pair0617 7 63 9 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0504.permutations
    pair_query0617.permutations (row_hnum_of_cached_queries integerGrams directData pair0504 pair0617 504 617 212 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0504
    pair_query0617 holo_map212 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 59 63 200 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    59 9 63 28 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0528 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 59 7 28 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4230
    ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 9 7 200 2 16 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4280 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0504_0673 :
    rowColumnCheck integerGrams directData pair0504 673 = true :=
  row_decoded_column integerGrams directData pair0504 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0673 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504
    pair0673 7 63 10 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0504.permutations pair_query0673.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0504 pair0673 504 673 212 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0673
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 58 63 72 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0479 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    58 10 63 156 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0527 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 58 7 156 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4231
    ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 10 7 72 2 16 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4279 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0504_0728 :
    rowColumnCheck integerGrams directData pair0504 728 = true :=
  row_decoded_column integerGrams directData pair0504 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504 pair0728 7 63 11 57 0 0 0 0 0 pair_query0504.permutations pair_query0728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0504 pair0728 504 728 212 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0728 holo_map212 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11
    57 63 64 1 33 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 57 11 63 148 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 57 7 148 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4232 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 11 7 64 1 19 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_0504_0946 :
    rowColumnCheck integerGrams directData pair0504 946 = true :=
  row_decoded_column integerGrams directData pair0504 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair0946 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504
    pair0946 7 63 15 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0504.permutations pair_query0946.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0504 pair0946 504 946 212 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0504 pair_query0946
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 61 63 68 1 23 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0484 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 15 63 144 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0530 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 61 7 144 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4236 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 61 15 7 68 1 39 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4282 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1593 (by decide +kernel) )) scalar036_01)

theorem coefficient_0504_1912 :
    rowColumnCheck integerGrams directData pair0504 1912 = true :=
  row_decoded_column integerGrams directData pair0504 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair1912 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0504 pair1912 7 63 40 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0504.permutations
    pair_query1912.permutations (row_hnum_of_cached_queries integerGrams directData pair0504 pair1912 504 1912 212 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0504
    pair_query1912 holo_map212 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 52 63 5 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0509 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    52 40 63 209 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0521 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 52 7 209 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4261 ordered_query3491 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    52 40 7 5 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4273 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) )) scalar056_02)

theorem coefficient_0504_1961 :
    rowColumnCheck integerGrams directData pair0504 1961 = true :=
  row_decoded_column integerGrams directData pair0504 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0504 pair1961 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0504
    pair1961 7 63 42 50 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0504.permutations pair_query1961.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0504 pair1961 504 1961 212 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0504 pair_query1961
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 50 63 193 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0511 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    50 42 63 21 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0519 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 50 7 21 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4263
    ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 50 42 7 193 3 17 12 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4271 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0505_0505 :
    rowColumnCheck integerGrams directData pair0505 505 = true :=
  row_decoded_column integerGrams directData pair0505 pair0505 505 pair_query0505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0505 pair0505 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0505
    pair0505 7 64 7 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0505.permutations pair_query0505.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0505 pair0505 505 505 150 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0505 pair_query0505 holo_map150 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 64 64 0 0 7 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 64 7 64 150 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0533 ordered_query0533 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 7 64 7 150 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4295 ordered_query4295 mixed_map150
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 7 7 0 0 64 7 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4295 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0505_1144 :
    rowColumnCheck integerGrams directData pair0505 1144 = true :=
  row_decoded_column integerGrams directData pair0505 pair1144 1144 pair_query1144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0505 pair1144 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0505
    pair1144 7 64 19 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0505.permutations pair_query1144.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0505 pair1144 505 1144 150 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0505 pair_query1144 holo_map150
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 61 64 6 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0488 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 19 64 144 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0530 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 61 7 144 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4307
    ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 19 7 6 2 16 13 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4349 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0505_1190 :
    rowColumnCheck integerGrams directData pair0505 1190 = true :=
  row_decoded_column integerGrams directData pair0505 pair1190 1190 pair_query1190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0505 pair1190 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0505
    pair1190 7 64 20 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0505.permutations pair_query1190.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0505 pair1190 505 1190 150 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0505 pair_query1190 holo_map150
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 60 64 130 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0489 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 20 64 20 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0529 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 60 7 20 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4308
    ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 20 7 130 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4348 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0506_0506 :
    rowColumnCheck integerGrams directData pair0506 506 = true :=
  row_decoded_column integerGrams directData pair0506 pair0506 506 pair_query0506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0506 pair0506 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0506
    pair0506 7 65 7 65 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0506.permutations pair_query0506.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0506 pair0506 506 506 182 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0506 pair_query0506 holo_map182 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 65 65 0 0 7 65 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 65 7 65 182 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0534 ordered_query0534 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 7 65 7 182 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4362 ordered_query4362 mixed_map182
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 7 7 0 0 65 7 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4420 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4362 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0506_1452 :
    rowColumnCheck integerGrams directData pair0506 1452 = true :=
  row_decoded_column integerGrams directData pair0506 pair1452 1452 pair_query1452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0506 pair1452 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0506
    pair1452 7 65 26 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0506.permutations pair_query1452.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0506 pair1452 506 1452 182 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0506 pair_query1452 holo_map182
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 61 65 38 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0495 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 26 65 144 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0530 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 61 7 144 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4381
    ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 26 7 38 2 16 13 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4416 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0506_1491 :
    rowColumnCheck integerGrams directData pair0506 1491 = true :=
  row_decoded_column integerGrams directData pair0506 pair1491 1491 pair_query1491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0506 pair1491 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0506
    pair1491 7 65 27 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0506.permutations pair_query1491.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0506 pair1491 506 1491 182 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0506 pair_query1491 holo_map182
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 60 65 162 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0496 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 27 65 20 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0529 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 60 7 20 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4382
    ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 27 7 162 2 16 11
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4415 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0507_0507 :
    rowColumnCheck integerGrams directData pair0507 507 = true :=
  row_decoded_column integerGrams directData pair0507 pair0507 507 pair_query0507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0507 pair0507 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0507
    pair0507 7 66 7 66 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0507.permutations pair_query0507.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0507 pair0507 507 507 180 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0507 pair_query0507 holo_map180 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 66 66 0 0 7 66 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 66 7 66 180 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0535 ordered_query0535 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 7 66 7 180 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4429
    ordered_query4429 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 66 7 7 0 0 66 7 67 1
    1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4488 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4429 (by decide +kernel) )) scalar036_04)

theorem coefficient_0507_1711 :
    rowColumnCheck integerGrams directData pair0507 1711 = true :=
  row_decoded_column integerGrams directData pair0507 pair1711 1711 pair_query1711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0507 pair1711 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0507
    pair1711 7 66 33 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0507.permutations pair_query1711.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0507 pair1711 507 1711 180 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0507 pair_query1711 holo_map180
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 61 66 36 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0502 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61
    33 66 144 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0530 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 61 7 144 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4455 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 61 33 7 36 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4483 ordered_query2218 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) )) scalar036_00)

theorem coefficient_0507_1743 :
    rowColumnCheck integerGrams directData pair0507 1743 = true :=
  row_decoded_column integerGrams directData pair0507 pair1743 1743 pair_query1743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0507 pair1743 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0507
    pair1743 7 66 34 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0507.permutations pair_query1743.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0507 pair1743 507 1743 180 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0507 pair_query1743 holo_map180
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 60 66 160 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0503 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60
    34 66 20 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0529 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 60 7 20 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4456 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 60 34 7 160 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4482 ordered_query2285 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
