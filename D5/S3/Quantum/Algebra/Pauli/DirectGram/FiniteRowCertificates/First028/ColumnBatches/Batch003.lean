/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch003.coefficient_1514_1726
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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

theorem coefficient_1514_1726 :
    rowColumnCheck integerGrams directData pair1514 1726 = true :=
  row_decoded_column integerGrams directData pair1514 pair1726 1726 pair_query1726.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1726 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514
    pair1726 28 44 34 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1514.permutations pair_query1726.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1514 pair1726 1514 1726 101 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1514 pair_query1726
    holo_map101 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 43 44 66 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1910 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    43 34 44 39 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1919 ordered_query2322 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 34 43 28 39 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2982
    ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 34 28 66 2 14 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2991 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1514_1752 :
    rowColumnCheck integerGrams directData pair1514 1752 = true :=
  row_decoded_column integerGrams directData pair1514 pair1752 1752 pair_query1752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514 pair1752 28 44 35 37 0 0 0 0 0 pair_query1514.permutations pair_query1752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1514 pair1752 1514 1752 101 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1514 pair_query1752 holo_map101 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    35 37 44 2 1 25 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 37 35 44 103 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query2389 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 37 28 103 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2983 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 35 28 2 1 17 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2985 ordered_query2373
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1514_1787 :
    rowColumnCheck integerGrams directData pair1514 1787 = true :=
  row_decoded_column integerGrams directData pair1514 pair1787 1787 pair_query1787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair1787 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1514 pair1787 28 44 36 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1514.permutations
    pair_query1787.permutations (row_hnum_of_cached_queries integerGrams directData pair1514 pair1787 1514 1787 101 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1514
    pair_query1787 holo_map101 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 41 44 6 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1912 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    41 36 44 99 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1917 ordered_query2456 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 36 41 28 99 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2984 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    41 36 28 6 2 14 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2989 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0419 (by decide +kernel) )) scalar056_02)

theorem coefficient_1514_2172 :
    rowColumnCheck integerGrams directData pair1514 2172 = true :=
  row_decoded_column integerGrams directData pair1514 pair2172 2172 pair_query2172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair2172 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1514 pair2172 28 44 52 66 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1514.permutations
    pair_query2172.permutations (row_hnum_of_cached_queries integerGrams directData pair1514 pair2172 1514 2172 101 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1514
    pair_query2172 holo_map101 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 66 44 51 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1928 ordered_query4466 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 66 52 44 86 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1942 ordered_query3528 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 52 66 28 86 3 17 13 18 (-1) 1 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3000 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 66 52 28 51 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3014 ordered_query3512
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) )) scalar056_02)

theorem coefficient_1514_2218 :
    rowColumnCheck integerGrams directData pair1514 2218 = true :=
  row_decoded_column integerGrams directData pair1514 pair2218 2218 pair_query2218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1514 pair2218 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1514
    pair2218 28 44 56 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1514.permutations pair_query2218.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1514 pair2218 1514 2218 101 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1514 pair_query2218 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 62 44 87 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1932 ordered_query4198 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 62 56 44 50 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1938 ordered_query3796 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 56 62 28 50 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3004
    ordered_query4182 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 62 56 28 87 3 15 13
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3010 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1515_0042 :
    rowColumnCheck integerGrams directData pair1515 42 = true :=
  row_decoded_column integerGrams directData pair1515 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0042 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1515 pair0042 28 45 0 42 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1515.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair0042 1515 42 69 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 42 45 102 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1876 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    42 0 45 35 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1918 ordered_query0045 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 0 42 28 35 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3015 ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 42 0 28 102 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3057 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1515_0301 :
    rowColumnCheck integerGrams directData pair1515 301 = true :=
  row_decoded_column integerGrams directData pair1515 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515 pair0301 28 45 4 43 0 0 0 0 0 pair_query1515.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1515 pair0301 1515 301 69 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    4 43 45 98 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1880 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 43 4 45 39 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1919 ordered_query0313 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 4 43 28 39 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3019 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 4 28 98 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3058 ordered_query0296 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1515_0537 :
    rowColumnCheck integerGrams directData pair1515 537 = true :=
  row_decoded_column integerGrams directData pair1515 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0537 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1515 pair0537 28 45 8 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1515.permutations
    pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair0537 1515 537 69 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 37 45 34 1 15 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1884 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 37 8 45 103 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1913 ordered_query0581 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 8 37 28 103 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3023 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    37 8 28 34 1 17 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3052 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0685 (by decide +kernel) )) scalar063_03)

theorem coefficient_1515_0596 :
    rowColumnCheck integerGrams directData pair1515 596 = true :=
  row_decoded_column integerGrams directData pair1515 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0596 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1515 pair0596 28 45 9 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1515.permutations
    pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair0596 1515 596 69 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 38 45 42 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1885 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    38 9 45 111 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1914 ordered_query0648 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 9 38 28 111 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3024
    ordered_query2574 mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 9 28 42 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3053 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1515_0654 :
    rowColumnCheck integerGrams directData pair1515 654 = true :=
  row_decoded_column integerGrams directData pair1515 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0654 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1515 pair0654 28 45 10 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1515.permutations
    pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair0654 1515 654 69 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 39 45 170 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1886 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    39 10 45 239 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1915 ordered_query0715 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 10 39 28 239 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3025
    ordered_query2641 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 10 28 170 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3054 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1515_0711 :
    rowColumnCheck integerGrams directData pair1515 711 = true :=
  row_decoded_column integerGrams directData pair1515 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0711 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1515 pair0711 28 45 11 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1515.permutations
    pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair0711 1515 711 69 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 40 45 162 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1887 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    40 11 45 231 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1916 ordered_query0782 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 11 40 28 231 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3026
    ordered_query2708 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 40 11 28 162 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3055 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1515_0767 :
    rowColumnCheck integerGrams directData pair1515 767 = true :=
  row_decoded_column integerGrams directData pair1515 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515 pair0767 28 45 12 41 0 0 0 0 0 pair_query1515.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1515 pair0767 1515 767 69 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    12 41 45 38 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 41 12 45 99 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1917 ordered_query0849 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 12 41 28 99 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3027 ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 12 28 38 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3056 ordered_query0832 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1515_1220 :
    rowColumnCheck integerGrams directData pair1515 1220 = true :=
  row_decoded_column integerGrams directData pair1515 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair1220 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1515 pair1220 28 45 21 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1515.permutations
    pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair1220 1515 1220 69 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 44 45 32 1 25 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1897 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 21 45 101 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1920 ordered_query1452
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 21 44 28 101 3 12 13 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3036 ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 21 28 32 1 27 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3059 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_1515_1515 :
    rowColumnCheck integerGrams directData pair1515 1515 = true :=
  row_decoded_column integerGrams directData pair1515 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair1515 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515
    pair1515 28 45 28 45 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1515.permutations pair_query1515.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1515 pair1515 1515 1515 69 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query1515 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 45 45 0 0 28 45 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1921 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45
    28 45 69 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1921 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 45 28 69 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3043
    ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 28 28 0 0 45 28 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3060 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3043 (by decide +kernel) )) scalar063_06)

theorem coefficient_1515_1761 :
    rowColumnCheck integerGrams directData pair1515 1761 = true :=
  row_decoded_column integerGrams directData pair1515 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair1761 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1515 pair1761 28 45 35 46 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1515.permutations
    pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair1761 1515 1761 69 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 46 45 2 1 25 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1911 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 46 35 45 71 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1922 ordered_query2390 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 35 46 28 71 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3050 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    46 35 28 2 1 27 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3061 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_1515_2083 :
    rowColumnCheck integerGrams directData pair1515 2083 = true :=
  row_decoded_column integerGrams directData pair1515 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515 pair2083 28 45 47 62 0 0 0 0 0 pair_query1515.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1515 pair2083 1515 2083 69 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    47 62 45 119 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1923 ordered_query4199 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 62 47 45 50 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1938 ordered_query3194 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 47 62 28 50 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3062 ordered_query4182
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 62 47 28 119 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3077 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1515_2154 :
    rowColumnCheck integerGrams directData pair1515 2154 = true :=
  row_decoded_column integerGrams directData pair1515 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair2154 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515
    pair2154 28 45 51 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1515.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1515 pair2154 1515 2154 69 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 51 63 45 115 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1927 ordered_query4266 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 63 51 45 54 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1939 ordered_query3462 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 51 63 28 54 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3066
    ordered_query4249 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 63 51 28 115 3 15 10
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3078 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1515_2163 :
    rowColumnCheck integerGrams directData pair1515 2163 = true :=
  row_decoded_column integerGrams directData pair1515 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1515 pair2163 28 45 52 57 0 0 0 0 0 pair_query1515.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1515 pair2163 1515 2163 69 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1515 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    52 57 45 51 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1928 ordered_query3864 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 57 52 45 118 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1933 ordered_query3529 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 52 57 28 118 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3067 ordered_query3847
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 57 52 28 51 2 21 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3072 ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )) scalar065_10)

theorem coefficient_1515_2181 :
    rowColumnCheck integerGrams directData pair1515 2181 = true :=
  row_decoded_column integerGrams directData pair1515 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1515 pair2181 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1515 pair2181 28 45 53 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1515.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair1515 pair2181 1515 2181 69 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1515
    pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 53 61 45 55 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1929 ordered_query4132 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    61 53 45 114 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1937 ordered_query3596 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 53 61 28 114 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3068 ordered_query4115 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 61 53 28 55 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3076 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_1516_0544 :
    rowColumnCheck integerGrams directData pair1516 544 = true :=
  row_decoded_column integerGrams directData pair1516 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair0544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516 pair0544 28 46 8 44 0 0 0 0 0 pair_query1516.permutations pair_query0544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1516 pair0544 1516 544 71 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1516 pair_query0544 holo_map071 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 44
    46 34 1 15 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0627 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 44 8 46 101 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query0582 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 44 28 101 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3090 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 8 28 34 1 37 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3126 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1485 (by decide +kernel) )) scalar065_10)

theorem coefficient_1516_0978 :
    rowColumnCheck integerGrams directData pair1516 978 = true :=
  row_decoded_column integerGrams directData pair1516 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair0978 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516 pair0978 28 46 16 42 0 0 0 0 0 pair_query1516.permutations pair_query0978.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1516 pair0978 1516 978 71 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1516 pair_query0978 holo_map071 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16
    42 46 100 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 42 16 46 35 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1918 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 16 42 28 35 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query2842
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 16 28 100 2 14 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3124 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_1516_1173 :
    rowColumnCheck integerGrams directData pair1516 1173 = true :=
  row_decoded_column integerGrams directData pair1516 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair1173 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1516 pair1173 28 46 20 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1516.permutations
    pair_query1173.permutations (row_hnum_of_cached_queries integerGrams directData pair1516 pair1173 1516 1173 71 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1516
    pair_query1173 holo_map071 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 43 46 96 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1896 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 43 20 46 39 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1919 ordered_query1386 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 20 43 28 39 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3102 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    43 20 28 96 2 14 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3125 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0419 (by decide +kernel) )) scalar056_02)

theorem coefficient_1516_1213 :
    rowColumnCheck integerGrams directData pair1516 1213 = true :=
  row_decoded_column integerGrams directData pair1516 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair1213 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516 pair1213 28 46 21 37 0 0 0 0 0 pair_query1516.permutations pair_query1213.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1516 pair1213 1516 1213 71 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1516 pair_query1213 holo_map071 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21
    37 46 32 1 25 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 37 21 46 103 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 37 28 103 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3103 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 21 28 32 1 17 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3119 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1516_1262 :
    rowColumnCheck integerGrams directData pair1516 1262 = true :=
  row_decoded_column integerGrams directData pair1516 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair1262 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516
    pair1262 28 46 22 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1516.permutations pair_query1262.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1516 pair1262 1516 1262 71 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1516 pair_query1262 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 41 46 36 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1898 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 41
    22 46 99 3 3 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1917 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 41 28 99 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3104
    ordered_query2775 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 22 28 36 2 14 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3123 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0419 (by decide +kernel) )) scalar056_06)

theorem coefficient_1516_1516 :
    rowColumnCheck integerGrams directData pair1516 1516 = true :=
  row_decoded_column integerGrams directData pair1516 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair1516 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516
    pair1516 28 46 28 46 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1516.permutations pair_query1516.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1516 pair1516 1516 1516 71 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1516 pair_query1516 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 46 46 0 0 28 46 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1922 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 46
    28 46 71 3 5 5 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1922 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 46 28 71 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3110
    ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 28 28 0 0 46 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3128 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3110 (by decide +kernel) )) scalar056_13)

theorem coefficient_1516_1760 :
    rowColumnCheck integerGrams directData pair1516 1760 = true :=
  row_decoded_column integerGrams directData pair1516 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair1760 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516
    pair1760 28 46 35 45 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1516.permutations pair_query1760.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1516 pair1760 1516 1760 71 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1516 pair_query1760 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 45 46 2 1 25 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1911 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45
    35 46 69 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1921 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 45 28 69 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3117
    ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 35 28 2 1 37 35 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3127 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1515 (by decide +kernel) )) scalar036_01)

theorem coefficient_1516_2170 :
    rowColumnCheck integerGrams directData pair1516 2170 = true :=
  row_decoded_column integerGrams directData pair1516 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair2170 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1516
    pair2170 28 46 52 64 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1516.permutations pair_query2170.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1516 pair2170 1516 2170 71 3 5 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1516 pair_query2170 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 64 46 51 2 6 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1928 ordered_query4334 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 64
    52 46 116 3 5 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1940 ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 52 64 28 116 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3134 ordered_query4316 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 64 52 28 51 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3146 ordered_query3512 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) )) scalar056_06)

theorem coefficient_1516_2195 :
    rowColumnCheck integerGrams directData pair1516 2195 = true :=
  row_decoded_column integerGrams directData pair1516 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1516 pair2195 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1516 pair2195 28 46 54 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1516.permutations
    pair_query2195.permutations (row_hnum_of_cached_queries integerGrams directData pair1516 pair2195 1516 2195 71 3 5 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1516
    pair_query2195 holo_map071 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 54 62 46 117 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1930 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 62 54 46 50 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1938 ordered_query3664
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 54 62 28 50 2 27 15 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3136 ordered_query4182 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 62 54 28 117 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query3144 ordered_query3646 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_1517_0555 :
    rowColumnCheck integerGrams directData pair1517 555 = true :=
  row_decoded_column integerGrams directData pair1517 pair0555 555 pair_query0555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair0555 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517
    pair0555 28 47 8 55 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1517.permutations pair_query0555.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1517 pair0555 1517 555 119 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1517 pair_query0555 holo_map119
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 55 47 34 1 15 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1884 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55
    8 47 85 2 6 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1931 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 55 28 85 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3713 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 8 28 34 1 8 5 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3204 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0325 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1517_1232 :
    rowColumnCheck integerGrams directData pair1517 1232 = true :=
  row_decoded_column integerGrams directData pair1517 pair1232 1232 pair_query1232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair1232 28 47 21 56 0 0 0 0 0 pair_query1517.permutations pair_query1232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair1232 1517 1232 119 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1232 holo_map119 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    21 56 47 32 1 25 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 56 21 47 87 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1932 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 56 28 87 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 21 28 32 1 8 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query1435
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_1517_1317 :
    rowColumnCheck integerGrams directData pair1517 1317 = true :=
  row_decoded_column integerGrams directData pair1517 pair1317 1317 pair_query1317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1317 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517
    pair1317 28 47 23 52 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1517.permutations pair_query1317.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1517 pair1317 1517 1317 119 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1317 holo_map119
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 52 47 68 1 15 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1899 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 23 47 51 2 6 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 52 28 51 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3172
    ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 23 28 68 1 8 5 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3201 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0325
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1517_1484 :
    rowColumnCheck integerGrams directData pair1517 1484 = true :=
  row_decoded_column integerGrams directData pair1517 pair1484 1484 pair_query1484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1484 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair1484 28 47 27 53 0 0 0 0 0 pair_query1517.permutations pair_query1484.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair1484 1517 1484 119 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1484 holo_map119 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    27 53 47 64 1 25 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1018 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 53 27 47 55 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1929 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27 53 28 55 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 27 28 64 1 8 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query1837 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_1517_1517 :
    rowColumnCheck integerGrams directData pair1517 1517 = true :=
  row_decoded_column integerGrams directData pair1517 pair1517 1517 pair_query1517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1517 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1517 pair1517 28 47 28 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1517.permutations
    pair_query1517.permutations (row_hnum_of_cached_queries integerGrams directData pair1517 pair1517 1517 1517 119 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1517
    pair_query1517 holo_map119 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 47 47 0 0 28 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1904 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1923 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 47 28 47 119 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1923 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28 47 28 119 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3177 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 28 28 0 0 47 28 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3177 (by decide +kernel) )) scalar036_03)

theorem coefficient_1517_1559 :
    rowColumnCheck integerGrams directData pair1517 1559 = true :=
  row_decoded_column integerGrams directData pair1517 pair1559 1559 pair_query1559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1559 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair1559 28 47 29 51 0 0 0 0 0 pair_query1517.permutations pair_query1559.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair1559 1517 1559 119 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1559 holo_map119 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    29 51 47 4 1 25 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1018 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 51 29 47 115 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1927 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29 51 28 115 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 29 28 4 1 8 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_1517_1769 :
    rowColumnCheck integerGrams directData pair1517 1769 = true :=
  row_decoded_column integerGrams directData pair1517 pair1769 1769 pair_query1769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair1769 28 47 35 54 0 0 0 0 0 pair_query1517.permutations pair_query1769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair1769 1517 1769 119 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1769 holo_map119 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    35 54 47 2 1 25 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1018 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 54 35 47 117 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1930 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35 54 28 117 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query3646
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 35 28 2 1 8 35 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3203 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_1517_1976 :
    rowColumnCheck integerGrams directData pair1517 1976 = true :=
  row_decoded_column integerGrams directData pair1517 pair1976 1976 pair_query1976.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair1976 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair1976 28 47 42 65 0 0 0 0 0 pair_query1517.permutations pair_query1976.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair1976 1517 1976 119 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query1976 holo_map119 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    42 65 47 35 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1918 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 65 42 47 84 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1941 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 65 28 84 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query4383
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 65 42 28 35 2 20 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3214 ordered_query2842 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1517_2042 :
    rowColumnCheck integerGrams directData pair1517 2042 = true :=
  row_decoded_column integerGrams directData pair1517 pair2042 2042 pair_query2042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1517 pair2042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1517 pair2042 28 47 45 62 0 0 0 0 0 pair_query1517.permutations pair_query2042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1517 pair2042 1517 2042 119 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1517 pair_query2042 holo_map119 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    45 62 47 69 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1921 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 62 45 47 50 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1938 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 45 62 28 50 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query4182
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 45 28 69 2 20 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1518_0613 :
    rowColumnCheck integerGrams directData pair1518 613 = true :=
  row_decoded_column integerGrams directData pair1518 pair0613 613 pair_query0613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1518 pair0613 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1518
    pair0613 28 48 9 55 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1518.permutations pair_query0613.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1518 pair0613 1518 613 127 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1518 pair_query0613 holo_map127
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 55 48 42 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1885 ordered_query3733 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 9 48 85 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1931 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 55 28 85 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3713 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 55 9 28 42 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3271 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1518_1360 :
    rowColumnCheck integerGrams directData pair1518 1360 = true :=
  row_decoded_column integerGrams directData pair1518 pair1360 1360 pair_query1360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1518 pair1360 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1518
    pair1360 28 48 24 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1518.permutations pair_query1360.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1518 pair1360 1518 1360 127 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1518 pair_query1360 holo_map127
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 52 48 76 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1900 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 24 48 51 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1656 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 24 52 28 51 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3240
    ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 24 28 76 2 6 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3268 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1518_1518 :
    rowColumnCheck integerGrams directData pair1518 1518 = true :=
  row_decoded_column integerGrams directData pair1518 pair1518 1518 pair_query1518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1518 pair1518 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1518
    pair1518 28 48 28 48 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1518.permutations pair_query1518.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1518 pair1518 1518 1518 127 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1518 pair_query1518 holo_map127
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 48 48 0 0 28 48 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1924 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 48
    28 48 127 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1924 ordered_query1924 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 28 48 28 127 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3244
    ordered_query3244 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 28 28 0 0 48 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3264 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3244 (by decide +kernel) )) scalar036_04)

theorem coefficient_1519_0670 :
    rowColumnCheck integerGrams directData pair1519 670 = true :=
  row_decoded_column integerGrams directData pair1519 pair0670 670 pair_query0670.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1519 pair0670 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1519
    pair0670 28 49 10 55 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1519.permutations pair_query0670.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1519 pair0670 1519 670 255 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1519 pair_query0670 holo_map255
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 55 49 170 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1886 ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 10 49 85 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1931 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 55 28 85 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3713 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55 10 28 170 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3338 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1519_1402 :
    rowColumnCheck integerGrams directData pair1519 1402 = true :=
  row_decoded_column integerGrams directData pair1519 pair1402 1402 pair_query1402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1519 pair1402 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1519
    pair1402 28 49 25 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1519.permutations pair_query1402.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1519 pair1402 1519 1402 255 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1519 pair_query1402 holo_map255
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 52 49 204 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1901 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 25 49 51 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 52 28 51 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3308
    ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 25 28 204 2 6 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3335 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1519_1519 :
    rowColumnCheck integerGrams directData pair1519 1519 = true :=
  row_decoded_column integerGrams directData pair1519 pair1519 1519 pair_query1519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1519 pair1519 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1519
    pair1519 28 49 28 49 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1519.permutations pair_query1519.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1519 pair1519 1519 1519 255 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1519 pair_query1519 holo_map255
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 49 49 0 0 28 49 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1925 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 49
    28 49 255 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1925 ordered_query1925 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 28 49 28 255 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3311
    ordered_query3311 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 28 28 0 0 49 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3332 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3311 (by decide +kernel) )) scalar036_04)

theorem coefficient_1520_0726 :
    rowColumnCheck integerGrams directData pair1520 726 = true :=
  row_decoded_column integerGrams directData pair1520 pair0726 726 pair_query0726.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1520 pair0726 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1520
    pair0726 28 50 11 55 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1520.permutations pair_query0726.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1520 pair0726 1520 726 247 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1520 pair_query0726 holo_map247
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 55 50 162 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1887 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 11 50 85 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1931 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0172
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 55 28 85 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3713 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 11 28 162 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3405 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1520_1443 :
    rowColumnCheck integerGrams directData pair1520 1443 = true :=
  row_decoded_column integerGrams directData pair1520 pair1443 1443 pair_query1443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1520 pair1443 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1520
    pair1443 28 50 26 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1520.permutations pair_query1443.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1520 pair1443 1520 1443 247 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1520 pair_query1443 holo_map247
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 52 50 196 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1902 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52 26 50 51 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 26 52 28 51 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3376
    ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 26 28 196 2 6 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3402 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1520_1520 :
    rowColumnCheck integerGrams directData pair1520 1520 = true :=
  row_decoded_column integerGrams directData pair1520 pair1520 1520 pair_query1520.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1520 pair1520 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1520
    pair1520 28 50 28 50 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1520.permutations pair_query1520.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1520 pair1520 1520 1520 247 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1520 pair_query1520 holo_map247
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 50 50 0 0 28 50 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1926 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 50
    28 50 247 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1926 ordered_query1926 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 28 50 28 247 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3378
    ordered_query3378 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 28 28 0 0 50 28 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3400 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3378 (by decide +kernel) )) scalar036_04)

theorem coefficient_1521_0781 :
    rowColumnCheck integerGrams directData pair1521 781 = true :=
  row_decoded_column integerGrams directData pair1521 pair0781 781 pair_query0781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair0781 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521 pair0781 28 51 12 55 0 0 0 0 0 pair_query1521.permutations pair_query0781.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1521 pair0781 1521 781 115 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1521 pair_query0781 holo_map115 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    12 55 51 38 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 55 12 51 85 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1931 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 55 28 85 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 12 28 38 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3472 ordered_query0832 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_1521_1277 :
    rowColumnCheck integerGrams directData pair1521 1277 = true :=
  row_decoded_column integerGrams directData pair1521 pair1277 1277 pair_query1277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1277 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521
    pair1277 28 51 22 56 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1521.permutations pair_query1277.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1521 pair1277 1521 1277 115 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1521 pair_query1277
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 56 51 36 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 56 22 51 87 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1932 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 56 28 87 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3439 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    56 22 28 36 2 6 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3473 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) )) scalar056_06)

theorem coefficient_1521_1318 :
    rowColumnCheck integerGrams directData pair1521 1318 = true :=
  row_decoded_column integerGrams directData pair1521 pair1318 1318 pair_query1318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1318 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521 pair1318 28 51 23 53 0 0 0 0 0 pair_query1521.permutations pair_query1318.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1521 pair1318 1521 1318 115 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1521 pair_query1318 holo_map115 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    23 53 51 68 1 15 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0638 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 53 23 51 55 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1929 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23 53 28 55 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 23 28 68 1 28 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query1569 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1125 (by decide +kernel) )) scalar065_10)

theorem coefficient_1521_1483 :
    rowColumnCheck integerGrams directData pair1521 1483 = true :=
  row_decoded_column integerGrams directData pair1521 pair1483 1483 pair_query1483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1483 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521
    pair1483 28 51 27 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1521.permutations pair_query1483.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1521 pair1483 1521 1483 115 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1521 pair_query1483
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 52 51 64 1 25 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1903 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    52 27 51 51 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 52 28 51 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3444 ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 52 27 28 64 1 38 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3469 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1555 (by decide +kernel) )) scalar036_01)

theorem coefficient_1521_1521 :
    rowColumnCheck integerGrams directData pair1521 1521 = true :=
  row_decoded_column integerGrams directData pair1521 pair1521 1521 pair_query1521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1521 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521
    pair1521 28 51 28 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1521.permutations pair_query1521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1521 pair1521 1521 1521 115 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1521 pair_query1521 holo_map115
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 51 51 0 0 28 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1927 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 51
    28 51 115 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1927 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 51 28 115 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3445
    ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 28 28 0 0 51 28 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3445 (by decide +kernel) )) scalar056_13)

theorem coefficient_1521_1555 :
    rowColumnCheck integerGrams directData pair1521 1555 = true :=
  row_decoded_column integerGrams directData pair1521 pair1555 1555 pair_query1555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1555 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521 pair1555 28 51 29 47 0 0 0 0 0 pair_query1521.permutations pair_query1555.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1521 pair1555 1521 1555 115 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1521 pair_query1555 holo_map115 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    29 47 51 4 1 25 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1008 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 47 29 51 119 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1923 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 47 28 119 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3446 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 29 28 4 1 18 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query1971 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0755 (by decide +kernel) )) scalar065_10)

theorem coefficient_1521_1800 :
    rowColumnCheck integerGrams directData pair1521 1800 = true :=
  row_decoded_column integerGrams directData pair1521 pair1800 1800 pair_query1800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair1800 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1521 pair1800 28 51 36 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1521.permutations
    pair_query1800.permutations (row_hnum_of_cached_queries integerGrams directData pair1521 pair1800 1521 1800 115 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1521
    pair_query1800 holo_map115 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 54 51 6 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1912 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    54 36 51 117 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1930 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 54 28 117 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3453 ordered_query3646 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 54 36 28 6 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3471 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) )) scalar056_02)

theorem coefficient_1521_2000 :
    rowColumnCheck integerGrams directData pair1521 2000 = true :=
  row_decoded_column integerGrams directData pair1521 pair2000 2000 pair_query2000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair2000 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1521 pair2000 28 51 43 65 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1521.permutations
    pair_query2000.permutations (row_hnum_of_cached_queries integerGrams directData pair1521 pair2000 1521 2000 115 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1521
    pair_query2000 holo_map115 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 43 65 51 39 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1919 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    65 43 51 84 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1941 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 65 28 84 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 65 43 28 39 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3482 ordered_query2909 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1521_2043 :
    rowColumnCheck integerGrams directData pair1521 2043 = true :=
  row_decoded_column integerGrams directData pair1521 pair2043 2043 pair_query2043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1521 pair2043 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1521
    pair2043 28 51 45 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1521.permutations pair_query2043.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1521 pair2043 1521 2043 115 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1521 pair_query2043
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 63 51 69 2 6 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1921 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    63 45 51 54 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1939 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45 63 28 54 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3462 ordered_query4249 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 63 45 28 69 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) )) scalar056_06)

theorem coefficient_1522_0055 :
    rowColumnCheck integerGrams directData pair1522 55 = true :=
  row_decoded_column integerGrams directData pair1522 pair0055 55 pair_query0055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair0055 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1522 pair0055 28 52 0 55 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1522.permutations
    pair_query0055.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair0055 1522 55 51 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query0055 holo_map051 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 55 52 102 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1876 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    55 0 52 85 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1931 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 55 28 85 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 0 28 102 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3539 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1522_0992 :
    rowColumnCheck integerGrams directData pair1522 992 = true :=
  row_decoded_column integerGrams directData pair1522 pair0992 992 pair_query0992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair0992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1522 pair0992 28 52 16 56 0 0 0 0 0 pair_query1522.permutations pair_query0992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1522 pair0992 1522 992 51 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1522 pair_query0992 holo_map051 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    16 56 52 100 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 56 16 52 87 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1932 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 56 28 87 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 16 28 100 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3540 ordered_query1100
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_1522_1312 :
    rowColumnCheck integerGrams directData pair1522 1312 = true :=
  row_decoded_column integerGrams directData pair1522 pair1312 1312 pair_query1312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1312 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1522 pair1312 28 52 23 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1522.permutations
    pair_query1312.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1312 1522 1312 51 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1312 holo_map051 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 47 52 68 1 15 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1899 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    47 23 52 119 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1923 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23 47 28 119 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3507
    ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 23 28 68 1 18 5 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3531 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0725
    (by decide +kernel) )) scalar063_03)

theorem coefficient_1522_1356 :
    rowColumnCheck integerGrams directData pair1522 1356 = true :=
  row_decoded_column integerGrams directData pair1522 pair1356 1356 pair_query1356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1356 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1522 pair1356 28 52 24 48 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1522.permutations
    pair_query1356.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1356 1522 1356 51 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1356 holo_map051 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 48 52 76 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1900 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    48 24 52 127 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1924 ordered_query1660 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 24 48 28 127 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3508
    ordered_query3244 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 24 28 76 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3532 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1522_1399 :
    rowColumnCheck integerGrams directData pair1522 1399 = true :=
  row_decoded_column integerGrams directData pair1522 pair1399 1399 pair_query1399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1399 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1522 pair1399 28 52 25 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1522.permutations
    pair_query1399.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1399 1522 1399 51 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1399 holo_map051 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 49 52 204 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1901 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    49 25 52 255 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1925 ordered_query1727 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 25 49 28 255 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3509
    ordered_query3311 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 25 28 204 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3533 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1522_1441 :
    rowColumnCheck integerGrams directData pair1522 1441 = true :=
  row_decoded_column integerGrams directData pair1522 pair1441 1441 pair_query1441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1441 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1522 pair1441 28 52 26 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1522.permutations
    pair_query1441.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1441 1522 1441 51 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1441 holo_map051 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 50 52 196 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1902 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    50 26 52 247 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1926 ordered_query1794 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 26 50 28 247 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3510
    ordered_query3378 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 26 28 196 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3534 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1522_1482 :
    rowColumnCheck integerGrams directData pair1522 1482 = true :=
  row_decoded_column integerGrams directData pair1522 pair1482 1482 pair_query1482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1482 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1522 pair1482 28 52 27 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1522.permutations
    pair_query1482.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1482 1522 1482 51 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1482 holo_map051 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 51 52 64 1 25 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1903 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1038 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 51 27 52 115 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1927 ordered_query1861 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 51 28 115 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3511 ordered_query3445 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 27 28 64 1 28 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3535 ordered_query1837 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1155 (by decide +kernel) )) scalar063_00)

theorem coefficient_1522_1522 :
    rowColumnCheck integerGrams directData pair1522 1522 = true :=
  row_decoded_column integerGrams directData pair1522 pair1522 1522 pair_query1522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1522 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1522
    pair1522 28 52 28 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1522.permutations pair_query1522.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1522 pair1522 1522 1522 51 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1522 pair_query1522 holo_map051
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 52 52 0 0 28 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1904 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1928 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 52
    28 52 51 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1928 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28 52 28 51 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3512 ordered_query3512 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 52 28 28 0 0 52 28 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query1904 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3512 (by decide +kernel) )) scalar063_06)

theorem coefficient_1522_1561 :
    rowColumnCheck integerGrams directData pair1522 1561 = true :=
  row_decoded_column integerGrams directData pair1522 pair1561 1561 pair_query1561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1561 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1522 pair1561 28 52 29 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1522.permutations
    pair_query1561.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair1561 1522 1561 51 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query1561 holo_map051 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 53 52 4 1 25 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1905 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    53 29 52 55 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1929 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 53 28 55 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3513
    ordered_query3579 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 29 28 4 1 28 35 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3537 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1155
    (by decide +kernel) )) scalar063_00)

theorem coefficient_1522_1599 :
    rowColumnCheck integerGrams directData pair1522 1599 = true :=
  row_decoded_column integerGrams directData pair1522 pair1599 1599 pair_query1599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1522 pair1599 28 52 30 54 0 0 0 0 0 pair_query1522.permutations pair_query1599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1522 pair1599 1522 1599 51 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1522 pair_query1599 holo_map051 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    30 54 52 70 2 21 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 54 30 52 117 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1930 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 54 28 117 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query3646
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 30 28 70 2 6 24 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3538 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_1522_1841 :
    rowColumnCheck integerGrams directData pair1522 1841 = true :=
  row_decoded_column integerGrams directData pair1522 pair1841 1841 pair_query1841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair1841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1522 pair1841 28 52 37 65 0 0 0 0 0 pair_query1522.permutations pair_query1841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1522 pair1841 1522 1841 51 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1522 pair_query1841 holo_map051 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 37 65 52 103 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1913 ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 65 37 52 84 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1941 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 65 28 84 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query4383
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 65 37 28 103 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3549 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1522_2024 :
    rowColumnCheck integerGrams directData pair1522 2024 = true :=
  row_decoded_column integerGrams directData pair1522 pair2024 2024 pair_query2024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair2024 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1522 pair2024 28 52 44 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1522.permutations
    pair_query2024.permutations (row_hnum_of_cached_queries integerGrams directData pair1522 pair2024 1522 2024 51 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1522
    pair_query2024 holo_map051 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44 66 52 101 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1920 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 66 44 52 86 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1942 ordered_query3000 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 66 28 86 3 14 13 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3528 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 66 44 28 101 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3550 ordered_query2976
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_1522_2037 :
    rowColumnCheck integerGrams directData pair1522 2037 = true :=
  row_decoded_column integerGrams directData pair1522 pair2037 2037 pair_query2037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1522 pair2037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1522 pair2037 28 52 45 57 0 0 0 0 0 pair_query1522.permutations pair_query2037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1522 pair2037 1522 2037 51 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1522 pair_query2037 holo_map051 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    28 45 57 52 69 2 6 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1921 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 57 45 52 118 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1933 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45 57 28 118 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3529 ordered_query3847
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 45 28 69 2 21 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3541 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
