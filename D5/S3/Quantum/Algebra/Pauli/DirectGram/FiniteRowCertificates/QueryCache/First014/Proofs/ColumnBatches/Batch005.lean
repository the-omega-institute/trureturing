/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch005.coefficient_0875_2119
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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

theorem coefficient_0875_2119 :
    rowColumnCheck integerGrams directData pair0875 2119 = true :=
  row_decoded_column integerGrams directData pair0875 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair2119 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0875 pair2119 14 42 49 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0875.permutations
    pair_query2119.permutations (row_hnum_of_cached_queries integerGrams directData pair0875 pair2119 875 2119 141 3 6 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0875
    pair_query2119 holo_map141 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 61 42 81 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0987 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    61 49 42 220 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0999 ordered_query3325 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 61 14 220 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2863 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    61 49 14 81 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2875 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0628 (by decide +kernel) )) scalar056_02)

theorem coefficient_0875_2150 :
    rowColumnCheck integerGrams directData pair0875 2150 = true :=
  row_decoded_column integerGrams directData pair0875 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair2150 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875
    pair2150 14 42 51 59 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0875.permutations pair_query2150.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0875 pair2150 875 2150 141 3 6 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0875 pair_query2150 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 59 42 221 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0989 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 51 42 80 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0997 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 59 14 80 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2865
    ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 51 14 221 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2873 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0876_0039 :
    rowColumnCheck integerGrams directData pair0876 39 = true :=
  row_decoded_column integerGrams directData pair0876 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0039 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0876 pair0039 14 43 0 39 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0876.permutations
    pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair0039 876 39 137 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 39 43 200 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    39 0 43 65 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0977 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 39 14 65 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2881
    ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 0 14 200 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2920 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0876_0106 :
    rowColumnCheck integerGrams directData pair0876 106 = true :=
  row_decoded_column integerGrams directData pair0876 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876 pair0106 14 43 1 40 0 0 0 0 0 pair_query0876.permutations pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0876 pair0106 876 106 137 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    1 40 43 192 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 40 1 43 73 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0978 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1 40 14 73 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 1 14 192 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0876_0168 :
    rowColumnCheck integerGrams directData pair0876 168 = true :=
  row_decoded_column integerGrams directData pair0876 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0168 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0876 pair0168 14 43 2 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0876.permutations
    pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair0168 876 168 137 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 37 43 64 1 12 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0940 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    37 2 43 201 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0975 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 37 14 201 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2883
    ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 2 14 64 1 17 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0682
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0876_0233 :
    rowColumnCheck integerGrams directData pair0876 233 = true :=
  row_decoded_column integerGrams directData pair0876 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876 pair0233 14 43 3 38 0 0 0 0 0 pair_query0876.permutations pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0876 pair0233 876 233 137 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    3 38 43 72 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 38 3 43 193 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 3 38 14 193 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2884 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 3 14 72 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0876_0422 :
    rowColumnCheck integerGrams directData pair0876 422 = true :=
  row_decoded_column integerGrams directData pair0876 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0422 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0876 pair0422 14 43 6 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0876.permutations
    pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair0422 876 422 137 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 41 43 68 1 32 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0944 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1307 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 41 6 43 205 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0979 ordered_query0445 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 41 14 205 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2887 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 41 6 14 68 1 37 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2922 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1502 (by decide +kernel) )) scalar063_00)

theorem coefficient_0876_0657 :
    rowColumnCheck integerGrams directData pair0876 657 = true :=
  row_decoded_column integerGrams directData pair0876 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0657 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0876 pair0657 14 43 10 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0876.permutations
    pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair0657 876 657 137 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 42 43 4 1 32 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0948 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    42 10 43 141 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0980 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 42 14 141 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2891
    ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 10 14 4 1 37 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2923 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1502
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0876_0876 :
    rowColumnCheck integerGrams directData pair0876 876 = true :=
  row_decoded_column integerGrams directData pair0876 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair0876 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876
    pair0876 14 43 14 43 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0876.permutations pair_query0876.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0876 pair0876 876 876 137 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query0876 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 43 43 0 0 14 43 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43
    14 43 137 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 43 14 137 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2895
    ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 14 14 0 0 43 14 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2924 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2895 (by decide +kernel) )) scalar063_06)

theorem coefficient_0876_1079 :
    rowColumnCheck integerGrams directData pair0876 1079 = true :=
  row_decoded_column integerGrams directData pair0876 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair1079 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0876 pair1079 14 43 18 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0876.permutations
    pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair1079 876 1079 137 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 44 43 66 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0956 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    44 18 43 203 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0982 ordered_query1249 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 18 44 14 203 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2899
    ordered_query2962 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 18 14 66 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2925 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0876_1395 :
    rowColumnCheck integerGrams directData pair0876 1395 = true :=
  row_decoded_column integerGrams directData pair0876 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair1395 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0876 pair1395 14 43 25 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0876.permutations
    pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair1395 876 1395 137 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 45 43 98 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0963 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    45 25 43 235 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0983 ordered_query1718 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 25 45 14 235 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2906
    ordered_query3029 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 25 14 98 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2926 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0876_1662 :
    rowColumnCheck integerGrams directData pair0876 1662 = true :=
  row_decoded_column integerGrams directData pair0876 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair1662 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0876 pair1662 14 43 32 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0876.permutations
    pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair1662 876 1662 137 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 46 43 96 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0970 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 46 32 43 233 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0984 ordered_query2187 mixed_map233 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 32 46 14 233 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2913 ordered_query3096 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    46 32 14 96 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2927 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0876_2080 :
    rowColumnCheck integerGrams directData pair0876 2080 = true :=
  row_decoded_column integerGrams directData pair0876 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair2080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876 pair2080 14 43 47 59 0 0 0 0 0 pair_query0876.permutations pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0876 pair2080 876 2080 137 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    47 59 43 217 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 59 47 43 80 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0997 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 59 14 80 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2928 ordered_query3967
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 59 47 14 217 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2940 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0876_2100 :
    rowColumnCheck integerGrams directData pair0876 2100 = true :=
  row_decoded_column integerGrams directData pair0876 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair2100 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876
    pair2100 14 43 48 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0876.permutations pair_query2100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0876 pair2100 876 2100 137 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query2100 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 60 43 209 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0986 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 48 43 88 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0998 ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 60 14 88 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2929 ordered_query4034
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 48 14 209 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2941 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0876_2115 :
    rowColumnCheck integerGrams directData pair0876 2115 = true :=
  row_decoded_column integerGrams directData pair0876 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair2115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0876 pair2115 14 43 49 57 0 0 0 0 0 pair_query0876.permutations pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0876 pair2115 876 2115 137 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0876 pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    49 57 43 81 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0987 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 57 49 43 216 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49 57 14 216 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2930 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 49 14 81 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query3297
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0876_2133 :
    rowColumnCheck integerGrams directData pair0876 2133 = true :=
  row_decoded_column integerGrams directData pair0876 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0876 pair2133 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0876 pair2133 14 43 50 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0876.permutations
    pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData pair0876 pair2133 876 2133 137 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0876
    pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 58 43 89 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0988 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    58 50 43 208 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0996 ordered_query3393 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50 58 14 208 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2931 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    58 50 14 89 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2939 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0877_0877 :
    rowColumnCheck integerGrams directData pair0877 877 = true :=
  row_decoded_column integerGrams directData pair0877 pair0877 877 pair_query0877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0877 pair0877 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0877
    pair0877 14 44 14 44 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0877.permutations pair_query0877.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0877 pair0877 877 877 203 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0877 pair_query0877 holo_map203 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 44 44 0 0 14 44 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 44 14 44 203 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0982 ordered_query0982 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 14 44 14 203 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2962 ordered_query2962 mixed_map203
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 14 14 0 0 44 14 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2992 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2962 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0877_1078 :
    rowColumnCheck integerGrams directData pair0877 1078 = true :=
  row_decoded_column integerGrams directData pair0877 pair1078 1078 pair_query1078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0877 pair1078 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0877
    pair1078 14 44 18 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0877.permutations pair_query1078.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0877 pair1078 877 1078 203 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0877 pair_query1078 holo_map203
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 43 44 66 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0956 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 18 44 137 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0981 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 43 14 137 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2966 ordered_query2895
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 18 14 66 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2991 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0877_1260 :
    rowColumnCheck integerGrams directData pair0877 1260 = true :=
  row_decoded_column integerGrams directData pair0877 pair1260 1260 pair_query1260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0877 pair1260 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0877
    pair1260 14 44 22 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0877.permutations pair_query1260.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0877 pair1260 877 1260 203 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0877 pair_query1260 holo_map203
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 39 44 138 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0960 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 22 44 65 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0977 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 39 14 65 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2970 ordered_query2627 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 39 22 14 138 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2987 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0878_0878 :
    rowColumnCheck integerGrams directData pair0878 878 = true :=
  row_decoded_column integerGrams directData pair0878 pair0878 878 pair_query0878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0878 pair0878 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0878
    pair0878 14 45 14 45 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0878.permutations pair_query0878.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0878 pair0878 878 878 235 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0878 pair_query0878 holo_map235 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 45 45 0 0 14 45 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 45 14 45 235 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0983 ordered_query0983 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 14 45 14 235 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3029 ordered_query3029 mixed_map235
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 14 14 0 0 45 14 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3060 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3029 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0878_1393 :
    rowColumnCheck integerGrams directData pair0878 1393 = true :=
  row_decoded_column integerGrams directData pair0878 pair1393 1393 pair_query1393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0878 pair1393 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0878
    pair1393 14 45 25 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0878.permutations pair_query1393.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0878 pair1393 878 1393 235 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0878 pair_query1393 holo_map235
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 43 45 98 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0963 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 25 45 137 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0981 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 43 14 137 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3040 ordered_query2895
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 25 14 98 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0878_1547 :
    rowColumnCheck integerGrams directData pair0878 1547 = true :=
  row_decoded_column integerGrams directData pair0878 pair1547 1547 pair_query1547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0878 pair1547 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0878
    pair1547 14 45 29 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0878.permutations pair_query1547.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0878 pair1547 878 1547 235 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0878 pair_query1547 holo_map235
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 39 45 170 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0967 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 29 45 65 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0977 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 39 14 65 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3044 ordered_query2627 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 29 14 170 2 14 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3054 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0879_0879 :
    rowColumnCheck integerGrams directData pair0879 879 = true :=
  row_decoded_column integerGrams directData pair0879 pair0879 879 pair_query0879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0879 pair0879 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0879
    pair0879 14 46 14 46 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0879.permutations pair_query0879.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0879 pair0879 879 879 233 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0879 pair_query0879 holo_map233 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 46 46 0 0 14 46 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 46 14 46 233 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0984 ordered_query0984 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 14 46 14 233 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3096 ordered_query3096 mixed_map233
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 14 14 0 0 46 14 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3128 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3096 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0879_1659 :
    rowColumnCheck integerGrams directData pair0879 1659 = true :=
  row_decoded_column integerGrams directData pair0879 pair1659 1659 pair_query1659.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0879 pair1659 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0879
    pair1659 14 46 32 43 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0879.permutations pair_query1659.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0879 pair1659 879 1659 233 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0879 pair_query1659 holo_map233
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 43 46 96 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0970 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43
    32 46 137 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0981 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 43 14 137 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3114
    ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 32 14 96 2 14 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3125 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0879_1785 :
    rowColumnCheck integerGrams directData pair0879 1785 = true :=
  row_decoded_column integerGrams directData pair0879 pair1785 1785 pair_query1785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0879 pair1785 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0879
    pair1785 14 46 36 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0879.permutations pair_query1785.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0879 pair1785 879 1785 233 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0879 pair_query1785 holo_map233
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 39 46 168 2 4 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0974 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39
    36 46 65 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0977 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 39 14 65 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3118
    ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 39 36 14 168 2 14 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3121 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0405 (by decide +kernel) )) scalar036_00)

theorem coefficient_0880_0184 :
    rowColumnCheck integerGrams directData pair0880 184 = true :=
  row_decoded_column integerGrams directData pair0880 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0184 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880
    pair0184 14 47 2 53 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0880.permutations pair_query0184.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0880 pair0184 880 184 217 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0184 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 53 47 64 1 12 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0940 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 2 47 153 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0991 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 2 53 14 153 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3151 ordered_query3565 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 2 14 64 1 8 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0322 (by decide +kernel) )) scalar036_02)

theorem coefficient_0880_0433 :
    rowColumnCheck integerGrams directData pair0880 433 = true :=
  row_decoded_column integerGrams directData pair0880 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0433 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair0433 14 47 6 52 0 0 0 0 0 pair_query0880.permutations pair_query0433.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair0433 880 433 217 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0433 holo_map217 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6
    52 47 68 1 32 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 52 6 47 157 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 52 14 157 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 6 14 68 1 8 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0342 (by decide +kernel) )) scalar065_10)

theorem coefficient_0880_0666 :
    rowColumnCheck integerGrams directData pair0880 666 = true :=
  row_decoded_column integerGrams directData pair0880 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0666 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair0666 14 47 10 51 0 0 0 0 0 pair_query0880.permutations pair_query0666.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair0666 880 666 217 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0666 holo_map217 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 51 47 4 1 32 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1298 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 51 10 47 221 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0989 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 51 14 221 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 10 14 4 1 8 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0342 (by decide +kernel) )) scalar065_10)

theorem coefficient_0880_0775 :
    rowColumnCheck integerGrams directData pair0880 775 = true :=
  row_decoded_column integerGrams directData pair0880 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0775 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880
    pair0775 14 47 12 49 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0880.permutations pair_query0775.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0880 pair0775 880 775 217 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0775 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 49 47 136 1 13 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0950 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 12 47 81 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0987 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 12 49 14 81 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3297 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 12 14 136 1 8 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0323 (by decide +kernel) )) scalar036_02)

theorem coefficient_0880_0830 :
    rowColumnCheck integerGrams directData pair0880 830 = true :=
  row_decoded_column integerGrams directData pair0880 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0830 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair0830 14 47 13 50 0 0 0 0 0 pair_query0880.permutations pair_query0830.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair0830 880 830 217 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0830 holo_map217 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    13 50 47 128 1 23 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0938 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 50 13 47 89 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0988 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 50 14 89 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 13 14 128 1 8 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0353 (by decide +kernel) )) scalar065_10)

theorem coefficient_0880_0880 :
    rowColumnCheck integerGrams directData pair0880 880 = true :=
  row_decoded_column integerGrams directData pair0880 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0880 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0880 pair0880 14 47 14 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0880.permutations
    pair_query0880.permutations (row_hnum_of_cached_queries integerGrams directData pair0880 pair0880 880 880 217 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0880
    pair_query0880 holo_map217 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 47 47 0 0 14 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0952 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0985 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 47 14 47 217 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0985 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 47 14 217 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3163 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 14 14 0 0 47 14 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3163 (by decide +kernel) )) scalar036_03)

theorem coefficient_0880_0933 :
    rowColumnCheck integerGrams directData pair0880 933 = true :=
  row_decoded_column integerGrams directData pair0880 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair0933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair0933 14 47 15 48 0 0 0 0 0 pair_query0880.permutations pair_query0933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair0933 880 933 217 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query0933 holo_map217 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 48 47 8 1 23 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0938 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 48 15 47 209 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0986 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 48 14 209 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 15 14 8 1 8 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0353 (by decide +kernel) )) scalar065_10)

theorem coefficient_0880_1896 :
    rowColumnCheck integerGrams directData pair0880 1896 = true :=
  row_decoded_column integerGrams directData pair0880 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair1896 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair1896 14 47 39 63 0 0 0 0 0 pair_query0880.permutations pair_query1896.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair1896 880 1896 217 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query1896 holo_map217 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    39 63 47 65 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0977 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 39 47 152 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 63 14 152 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query4235
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 39 14 65 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3212 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0880_1994 :
    rowColumnCheck integerGrams directData pair0880 1994 = true :=
  row_decoded_column integerGrams directData pair0880 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0880 pair1994 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0880 pair1994 14 47 43 59 0 0 0 0 0 pair_query0880.permutations pair_query1994.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0880 pair1994 880 1994 217 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0880 pair_query1994 holo_map217 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    43 59 47 137 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 59 43 47 80 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0997 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 59 14 80 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query3967
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 43 14 137 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3208 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0881_0248 :
    rowColumnCheck integerGrams directData pair0881 248 = true :=
  row_decoded_column integerGrams directData pair0881 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881 pair0248 14 48 3 53 0 0 0 0 0 pair_query0881.permutations pair_query0248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0881 pair0248 881 248 209 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0248 holo_map209 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3
    53 48 72 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 53 3 48 153 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query0249 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 53 14 153 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 3 14 72 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0881_0493 :
    rowColumnCheck integerGrams directData pair0881 493 = true :=
  row_decoded_column integerGrams directData pair0881 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0493 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0881 pair0493 14 48 7 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0881.permutations
    pair_query0493.permutations (row_hnum_of_cached_queries integerGrams directData pair0881 pair0493 881 493 209 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0881
    pair_query0493 holo_map209 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 52 48 76 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    52 7 48 157 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0990 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 52 14 157 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3223
    ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 7 14 76 2 6 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3268 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0881_0722 :
    rowColumnCheck integerGrams directData pair0881 722 = true :=
  row_decoded_column integerGrams directData pair0881 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0722 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881
    pair0722 14 48 11 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0881.permutations pair_query0722.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0881 pair0722 881 722 209 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0722
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 51 48 12 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0949 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    51 11 48 221 3 6 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0989 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 51 14 221 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3227
    ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 11 14 12 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0881_0776 :
    rowColumnCheck integerGrams directData pair0881 776 = true :=
  row_decoded_column integerGrams directData pair0881 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0776 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881 pair0776 14 48 12 50 0 0 0 0 0 pair_query0881.permutations pair_query0776.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0881 pair0776 881 776 209 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0776 holo_map209 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    12 50 48 136 1 13 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 50 12 48 89 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0988 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 50 14 89 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 12 14 136 1 28 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0881_0829 :
    rowColumnCheck integerGrams directData pair0881 829 = true :=
  row_decoded_column integerGrams directData pair0881 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0829 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881
    pair0829 14 48 13 49 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0881.permutations pair_query0829.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0881 pair0829 881 829 209 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0829
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 49 48 128 1 23 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0951 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    49 13 48 81 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0987 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 49 14 81 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3229
    ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 13 14 128 1 38 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0881_0881 :
    rowColumnCheck integerGrams directData pair0881 881 = true :=
  row_decoded_column integerGrams directData pair0881 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0881 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881
    pair0881 14 48 14 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0881.permutations pair_query0881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0881 pair0881 881 881 209 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0881 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 48 48 0 0 14 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48
    14 48 209 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0986 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 48 14 209 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3230
    ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 14 14 0 0 48 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3230 (by decide +kernel) )) scalar056_13)

theorem coefficient_0881_0932 :
    rowColumnCheck integerGrams directData pair0881 932 = true :=
  row_decoded_column integerGrams directData pair0881 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair0932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881 pair0932 14 48 15 47 0 0 0 0 0 pair_query0881.permutations pair_query0932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0881 pair0932 881 932 209 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0881 pair_query0932 holo_map209 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 47 48 8 1 23 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 47 15 48 217 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 47 14 217 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3231 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 15 14 8 1 18 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0881_1923 :
    rowColumnCheck integerGrams directData pair0881 1923 = true :=
  row_decoded_column integerGrams directData pair0881 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair1923 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0881 pair1923 14 48 40 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0881.permutations
    pair_query1923.permutations (row_hnum_of_cached_queries integerGrams directData pair0881 pair1923 881 1923 209 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0881
    pair_query1923 holo_map209 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 63 48 73 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0978 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    63 40 48 152 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1001 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 40 63 14 152 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3256 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 63 40 14 73 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3279 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0881_1995 :
    rowColumnCheck integerGrams directData pair0881 1995 = true :=
  row_decoded_column integerGrams directData pair0881 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0881 pair1995 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0881
    pair1995 14 48 43 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0881.permutations pair_query1995.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0881 pair1995 881 1995 209 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0881 pair_query1995
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 60 48 137 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0981 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    60 43 48 88 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0998 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 60 14 88 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3259
    ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 60 43 14 137 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3276 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0882_0053 :
    rowColumnCheck integerGrams directData pair0882 53 = true :=
  row_decoded_column integerGrams directData pair0882 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0053 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0882 pair0053 14 49 0 53 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0882.permutations
    pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair0053 882 53 81 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 53 49 200 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    53 0 49 153 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0991 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 53 14 153 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3283
    ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 0 14 200 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3336 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0882_0310 :
    rowColumnCheck integerGrams directData pair0882 310 = true :=
  row_decoded_column integerGrams directData pair0882 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882 pair0310 14 49 4 52 0 0 0 0 0 pair_query0882.permutations pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0882 pair0310 882 310 81 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4
    52 49 204 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 52 4 49 157 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 4 52 14 157 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 4 14 204 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0882_0551 :
    rowColumnCheck integerGrams directData pair0882 551 = true :=
  row_decoded_column integerGrams directData pair0882 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882 pair0551 14 49 8 51 0 0 0 0 0 pair_query0882.permutations pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0882 pair0551 882 551 81 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    51 49 140 2 25 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 51 8 49 221 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0989 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 8 51 14 221 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3291 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 8 14 140 2 6 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0882_0773 :
    rowColumnCheck integerGrams directData pair0882 773 = true :=
  row_decoded_column integerGrams directData pair0882 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0773 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0882 pair0773 14 49 12 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0882.permutations
    pair_query0773.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair0773 882 773 81 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query0773 holo_map081 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 47 49 136 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0950 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    47 12 49 217 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0985 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 47 14 217 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3295
    ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 12 14 136 1 18 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0723
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0882_0828 :
    rowColumnCheck integerGrams directData pair0882 828 = true :=
  row_decoded_column integerGrams directData pair0882 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0828 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0882 pair0828 14 49 13 48 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0882.permutations
    pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair0828 882 828 81 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 48 49 128 1 23 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0951 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 48 13 49 209 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0986 ordered_query0920 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 48 14 209 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3296 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 48 13 14 128 1 28 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3331 ordered_query0885 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_0882_0882 :
    rowColumnCheck integerGrams directData pair0882 882 = true :=
  row_decoded_column integerGrams directData pair0882 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0882 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882
    pair0882 14 49 14 49 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0882.permutations pair_query0882.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0882 pair0882 882 882 81 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query0882 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 49 49 0 0 14 49 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 14 49 81 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0987 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 49 14 81 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3297
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 14 14 0 0 49 14 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3297 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0882_0935 :
    rowColumnCheck integerGrams directData pair0882 935 = true :=
  row_decoded_column integerGrams directData pair0882 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair0935 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0882 pair0935 14 49 15 50 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0882.permutations
    pair_query0935.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair0935 882 935 81 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query0935 holo_map081 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 50 49 8 1 23 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0953 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    50 15 49 89 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0988 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 50 14 89 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3298
    ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 15 14 8 1 28 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3333 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0882_1275 :
    rowColumnCheck integerGrams directData pair0882 1275 = true :=
  row_decoded_column integerGrams directData pair0882 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1275 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0882 pair1275 14 49 22 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0882.permutations
    pair_query1275.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair1275 882 1275 81 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query1275 holo_map081 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 54 49 138 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0960 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    54 22 49 219 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0992 ordered_query1523 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 22 54 14 219 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3305
    ordered_query3632 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 22 14 138 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3337 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0882_1563 :
    rowColumnCheck integerGrams directData pair0882 1563 = true :=
  row_decoded_column integerGrams directData pair0882 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1563 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0882 pair1563 14 49 29 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0882.permutations
    pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair1563 882 1563 81 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 55 49 170 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0967 ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    55 29 49 251 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0993 ordered_query1992 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 29 55 14 251 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3312
    ordered_query3699 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55 29 14 170 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3338 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0882_1802 :
    rowColumnCheck integerGrams directData pair0882 1802 = true :=
  row_decoded_column integerGrams directData pair0882 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1802 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0882 pair1802 14 49 36 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0882.permutations
    pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair1802 882 1802 81 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 56 49 168 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0974 ordered_query3801 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 56 36 49 249 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0994 ordered_query2461 mixed_map249 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 36 56 14 249 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3319 ordered_query3766 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    56 36 14 168 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3339 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0882_1839 :
    rowColumnCheck integerGrams directData pair0882 1839 = true :=
  row_decoded_column integerGrams directData pair0882 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882 pair1839 14 49 37 63 0 0 0 0 0 pair_query0882.permutations pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0882 pair1839 882 1839 81 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    37 63 49 201 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 37 49 152 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query2528 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 63 14 152 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3320 ordered_query4235
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 37 14 201 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3346 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0882_1948 :
    rowColumnCheck integerGrams directData pair0882 1948 = true :=
  row_decoded_column integerGrams directData pair0882 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1948 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882
    pair1948 14 49 41 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0882.permutations pair_query1948.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0882 pair1948 882 1948 81 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query1948 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 62 49 205 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0979 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 41 49 156 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1000 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 62 14 156 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3324 ordered_query4168
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 41 14 205 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3345 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0882_1972 :
    rowColumnCheck integerGrams directData pair0882 1972 = true :=
  row_decoded_column integerGrams directData pair0882 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1972 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0882 pair1972 14 49 42 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0882.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair0882 pair1972 882 1972 81 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0882
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 61 49 141 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0980 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    61 42 49 220 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0999 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 61 14 220 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3325 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    61 42 14 141 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3344 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0882_1992 :
    rowColumnCheck integerGrams directData pair0882 1992 = true :=
  row_decoded_column integerGrams directData pair0882 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0882 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0882 pair1992 14 49 43 57 0 0 0 0 0 pair_query0882.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0882 pair1992 882 1992 81 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0882 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    43 57 49 137 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 57 43 49 216 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 57 14 216 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3326 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 43 14 137 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3340 ordered_query2895 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0883_0119 :
    rowColumnCheck integerGrams directData pair0883 119 = true :=
  row_decoded_column integerGrams directData pair0883 pair0119 119 pair_query0119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883 pair0119 14 50 1 53 0 0 0 0 0 pair_query0883.permutations pair_query0119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0883 pair0119 883 119 89 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0119 holo_map089 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 53
    50 192 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 53 1 50 153 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 53 14 153 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 1 14 192 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0883_0372 :
    rowColumnCheck integerGrams directData pair0883 372 = true :=
  row_decoded_column integerGrams directData pair0883 pair0372 372 pair_query0372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0372 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883
    pair0372 14 50 5 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0883.permutations pair_query0372.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0883 pair0372 883 372 89 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0372 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 52 50 196 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 5 50 157 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0990 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 52 14 157 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3355 ordered_query3498
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 5 14 196 2 6 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) )) scalar056_06)

theorem coefficient_0883_0609 :
    rowColumnCheck integerGrams directData pair0883 609 = true :=
  row_decoded_column integerGrams directData pair0883 pair0609 609 pair_query0609.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0609 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0883 pair0609 14 50 9 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0883.permutations
    pair_query0609.permutations (row_hnum_of_cached_queries integerGrams directData pair0883 pair0609 883 609 89 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0883
    pair_query0609 holo_map089 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 51 50 132 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    51 9 50 221 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0989 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 51 14 221 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3359 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    51 9 14 132 2 6 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3401 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) )) scalar056_02)

theorem coefficient_0883_0774 :
    rowColumnCheck integerGrams directData pair0883 774 = true :=
  row_decoded_column integerGrams directData pair0883 pair0774 774 pair_query0774.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0774 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883 pair0774 14 50 12 48 0 0 0 0 0 pair_query0883.permutations pair_query0774.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0883 pair0774 883 774 89 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0774 holo_map089 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 48
    50 136 1 13 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 48 12 50 209 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0986 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 48 14 209 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 12 14 136 1 38 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0883_0827 :
    rowColumnCheck integerGrams directData pair0883 827 = true :=
  row_decoded_column integerGrams directData pair0883 pair0827 827 pair_query0827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883 pair0827 14 50 13 47 0 0 0 0 0 pair_query0883.permutations pair_query0827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0883 pair0827 883 827 89 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0827 holo_map089 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 47
    50 128 1 23 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 47 13 50 217 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 47 14 217 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3363 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 13 14 128 1 18 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0883_0883 :
    rowColumnCheck integerGrams directData pair0883 883 = true :=
  row_decoded_column integerGrams directData pair0883 pair0883 883 pair_query0883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0883 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883
    pair0883 14 50 14 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0883.permutations pair_query0883.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0883 pair0883 883 883 89 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0883 holo_map089 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 50 50 0 0 14 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0988 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 14 50 89 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0988 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 50 14 89 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3364 ordered_query3364
    mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 14 14 0 0 50 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3364 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0883_0934 :
    rowColumnCheck integerGrams directData pair0883 934 = true :=
  row_decoded_column integerGrams directData pair0883 pair0934 934 pair_query0934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair0934 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883
    pair0934 14 50 15 49 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0883.permutations pair_query0934.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0883 pair0934 883 934 89 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0883 pair_query0934 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 49 50 8 1 23 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0953 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 15 50 81 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0987 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 49 14 81 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3297 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 15 14 8 1 38 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3399 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553 (by decide +kernel) )) scalar036_01)

theorem coefficient_0883_1868 :
    rowColumnCheck integerGrams directData pair0883 1868 = true :=
  row_decoded_column integerGrams directData pair0883 pair1868 1868 pair_query1868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair1868 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0883
    pair1868 14 50 38 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0883.permutations pair_query1868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0883 pair1868 883 1868 89 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0883 pair_query1868 holo_map089
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 63 50 193 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0976 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 38 50 152 2 4 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1001 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 63 14 152 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3388
    ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 38 14 193 3 14 10
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3413 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0883_1993 :
    rowColumnCheck integerGrams directData pair0883 1993 = true :=
  row_decoded_column integerGrams directData pair0883 pair1993 1993 pair_query1993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0883 pair1993 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0883 pair1993 14 50 43 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0883.permutations
    pair_query1993.permutations (row_hnum_of_cached_queries integerGrams directData pair0883 pair1993 883 1993 89 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0883
    pair_query1993 holo_map089 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 58 50 137 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0981 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    58 43 50 208 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0996 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 58 14 208 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3393 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    58 43 14 137 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3408 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0657 (by decide +kernel) )) scalar056_02)

theorem coefficient_0884_0183 :
    rowColumnCheck integerGrams directData pair0884 183 = true :=
  row_decoded_column integerGrams directData pair0884 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0884 pair0183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0884 pair0183 14 51 2 52 0 0 0 0 0 pair_query0884.permutations pair_query0183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0884 pair0183 884 183 221 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0884 pair_query0183 holo_map221 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2
    52 51 64 1 12 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 52 2 51 157 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 52 14 157 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 2 14 64 1 38 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
