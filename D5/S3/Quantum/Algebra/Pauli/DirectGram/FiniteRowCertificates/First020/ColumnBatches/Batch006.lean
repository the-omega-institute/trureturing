/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch006.coefficient_1185_1768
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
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

theorem coefficient_1185_1768 :
    rowColumnCheck integerGrams directData pair1185 1768 = true :=
  row_decoded_column integerGrams directData pair1185 pair1768 1768 pair_query1768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1768 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185
    pair1768 20 55 35 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1185.permutations pair_query1768.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1185 pair1768 1185 1768 53 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1768 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 53 55 98 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1375 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53 35 55 87 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1393 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 35 53 20 87 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3720 ordered_query3571
    mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 35 20 98 2 15 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3738 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) )) scalar056_06)

theorem coefficient_1185_1798 :
    rowColumnCheck integerGrams directData pair1185 1798 = true :=
  row_decoded_column integerGrams directData pair1185 pair1798 1798 pair_query1798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1798 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1185 pair1798 20 55 36 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1185.permutations
    pair_query1798.permutations (row_hnum_of_cached_queries integerGrams directData pair1185 pair1798 1185 1798 53 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1185
    pair_query1798 holo_map053 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 52 55 102 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1376 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    52 36 55 83 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1392 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 36 52 20 83 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3721
    ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 36 20 102 2 15 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3737 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1185_1952 :
    rowColumnCheck integerGrams directData pair1185 1952 = true :=
  row_decoded_column integerGrams directData pair1185 pair1952 1952 pair_query1952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1952 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1185 pair1952 20 55 41 66 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1185.permutations
    pair_query1952.permutations (row_hnum_of_cached_queries integerGrams directData pair1185 pair1952 1185 1952 53 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1185
    pair_query1952 holo_map053 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 66 55 3 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1381 ordered_query4477 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 66 41 55 54 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1406 ordered_query2802 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 41 66 20 54 3 15 13 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3726 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 66 41 20 3 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3751 ordered_query2767
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) )) scalar056_02)

theorem coefficient_1185_2062 :
    rowColumnCheck integerGrams directData pair1185 2062 = true :=
  row_decoded_column integerGrams directData pair1185 pair2062 2062 pair_query2062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair2062 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185
    pair2062 20 55 46 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1185.permutations pair_query2062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1185 pair2062 1185 2062 53 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1185 pair_query2062
    holo_map053 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 46 61 55 39 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1386 ordered_query4142 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    61 46 55 18 2 5 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1401 ordered_query3137 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 46 61 20 18 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3731 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 61 46 20 39 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3746 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_1186_0313 :
    rowColumnCheck integerGrams directData pair1186 313 = true :=
  row_decoded_column integerGrams directData pair1186 pair0313 313 pair_query0313.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair0313 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186 pair0313 20 56 4 55 0 0 0 0 0 pair_query1186.permutations pair_query0313.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1186 pair0313 1186 313 55 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1186 pair_query0313 holo_map055 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4
    55 56 2 1 14 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0588 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 4 56 53 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query0324 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 55 20 53 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3756 ordered_query3705
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 4 20 2 1 38 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3807 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1524 (by decide +kernel) )) scalar065_10)

theorem coefficient_1186_1186 :
    rowColumnCheck integerGrams directData pair1186 1186 = true :=
  row_decoded_column integerGrams directData pair1186 pair1186 1186 pair_query1186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1186 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186
    pair1186 20 56 20 56 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1186.permutations pair_query1186.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1186 pair1186 1186 1186 55 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1186 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 56 56 0 0 20 56 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 56
    20 56 55 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1396 ordered_query1396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 20 56 20 55 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3772
    ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 20 20 0 0 56 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3808 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3772 (by decide +kernel) )) scalar056_13)

theorem coefficient_1186_1316 :
    rowColumnCheck integerGrams directData pair1186 1316 = true :=
  row_decoded_column integerGrams directData pair1186 pair1316 1316 pair_query1316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186 pair1316 20 56 23 51 0 0 0 0 0 pair_query1186.permutations pair_query1316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1186 pair1316 1186 1316 55 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1316 holo_map055 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    23 51 56 36 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 51 23 56 19 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 51 20 19 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3775 ordered_query3437
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 23 20 36 2 15 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3803 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_1186_1478 :
    rowColumnCheck integerGrams directData pair1186 1478 = true :=
  row_decoded_column integerGrams directData pair1186 pair1478 1478 pair_query1478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186 pair1478 20 56 27 47 0 0 0 0 0 pair_query1186.permutations pair_query1478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1186 pair1478 1186 1478 55 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1478 holo_map055 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    27 47 56 32 1 34 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1368 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 47 27 56 23 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 27 47 20 23 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3779 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 27 20 32 1 18 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3799 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0744 (by decide +kernel) )) scalar065_10)

theorem coefficient_1186_1523 :
    rowColumnCheck integerGrams directData pair1186 1523 = true :=
  row_decoded_column integerGrams directData pair1186 pair1523 1523 pair_query1523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1523 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1186 pair1523 20 56 28 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1186.permutations
    pair_query1523.permutations (row_hnum_of_cached_queries integerGrams directData pair1186 pair1523 1186 1523 55 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1186
    pair_query1523 holo_map055 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 53 56 96 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1368 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 53 28 56 87 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1393 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 53 20 87 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3780 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    53 28 20 96 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3805 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) )) scalar056_02)

theorem coefficient_1186_1560 :
    rowColumnCheck integerGrams directData pair1186 1560 = true :=
  row_decoded_column integerGrams directData pair1186 pair1560 1560 pair_query1560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1560 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186
    pair1560 20 56 29 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1186.permutations pair_query1560.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1186 pair1560 1186 1560 55 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1560 holo_map055
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 52 56 100 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1369 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 52
    29 56 83 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1392 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 29 52 20 83 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3781
    ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 29 20 100 2 15 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3804 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0443 (by decide +kernel) )) scalar056_06)

theorem coefficient_1186_1737 :
    rowColumnCheck integerGrams directData pair1186 1737 = true :=
  row_decoded_column integerGrams directData pair1186 pair1737 1737 pair_query1737.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1737 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186
    pair1737 20 56 34 54 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1186.permutations pair_query1737.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1186 pair1737 1186 1737 55 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1737
    holo_map055 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 54 56 34 1 24 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1374 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0988 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 54 34 56 21 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1394 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 54 20 21 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3786 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    54 34 20 34 1 38 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3806 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1554 (by decide +kernel) )) scalar036_01)

theorem coefficient_1186_1951 :
    rowColumnCheck integerGrams directData pair1186 1951 = true :=
  row_decoded_column integerGrams directData pair1186 pair1951 1951 pair_query1951.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1951 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1186
    pair1951 20 56 41 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1186.permutations pair_query1951.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1186 pair1951 1186 1951 55 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1951
    holo_map055 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 41 65 56 3 2 5 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1381 ordered_query4411 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 65
    41 56 52 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1405 ordered_query2803 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 41 65 20 52 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3793 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 65 41 20 3 2 23 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3817 ordered_query2767 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) )) scalar056_06)

theorem coefficient_1186_2041 :
    rowColumnCheck integerGrams directData pair1186 2041 = true :=
  row_decoded_column integerGrams directData pair1186 pair2041 2041 pair_query2041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair2041 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1186 pair2041 20 56 45 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1186.permutations
    pair_query2041.permutations (row_hnum_of_cached_queries integerGrams directData pair1186 pair2041 1186 2041 55 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1186
    pair_query2041 holo_map055 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 45 61 56 37 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1385 ordered_query4143 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 61 45 56 18 2 5 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1401 ordered_query3071 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 45 61 20 18 2 23 14 28 (-1) 1 2556943669287072203584182165
    (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3797 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 61 45 20 37 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3813 ordered_query3035
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_1187_0322 :
    rowColumnCheck integerGrams directData pair1187 322 = true :=
  row_decoded_column integerGrams directData pair1187 pair0322 322 pair_query0322.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair0322 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187
    pair0322 20 57 4 64 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1187.permutations pair_query0322.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1187 pair0322 1187 322 22 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1187 pair_query0322 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 64 57 2 1 14 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1344 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64
    4 57 20 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 64 20 20 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query3823 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 64
    4 20 2 1 9 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3883 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0364 (by decide +kernel) )) scalar036_02)

theorem coefficient_1187_0997 :
    rowColumnCheck integerGrams directData pair1187 997 = true :=
  row_decoded_column integerGrams directData pair1187 pair0997 997 pair_query0997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair0997 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187
    pair0997 20 57 16 61 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1187.permutations pair_query0997.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1187 pair0997 1187 997 22 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1187 pair_query0997 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 61 57 4 1 14 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1356 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61 16 57 18 2 5 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 16 61 20 18 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3835
    ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 16 20 4 1 9 4 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3880 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0364
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1187_1187 :
    rowColumnCheck integerGrams directData pair1187 1187 = true :=
  row_decoded_column integerGrams directData pair1187 pair1187 1187 pair_query1187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1187 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1187 pair1187 20 57 20 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1187.permutations
    pair_query1187.permutations (row_hnum_of_cached_queries integerGrams directData pair1187 pair1187 1187 1187 22 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1187
    pair_query1187 holo_map022 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 57 57 0 0 20 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1360 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1397 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 57 20 57 22 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1397 ordered_query1397 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 20 57 20 22 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query3839 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 57 20 20 0 0 57 20 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query1360
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3839 (by decide +kernel) )) scalar036_03)

theorem coefficient_1187_1239 :
    rowColumnCheck integerGrams directData pair1187 1239 = true :=
  row_decoded_column integerGrams directData pair1187 pair1239 1239 pair_query1239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1239 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair1239 20 57 21 63 0 0 0 0 0 pair_query1187.permutations pair_query1239.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair1239 1187 1239 22 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1239 holo_map022 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21
    63 57 64 1 34 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 63 21 57 86 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1403 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 21 63 20 86 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query4241
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 21 20 64 1 9 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3882 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_1187_1283 :
    rowColumnCheck integerGrams directData pair1187 1283 = true :=
  row_decoded_column integerGrams directData pair1187 pair1283 1283 pair_query1283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair1283 20 57 22 62 0 0 0 0 0 pair_query1187.permutations pair_query1283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair1283 1187 1283 22 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1283 holo_map022 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22
    62 57 68 1 24 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0979 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 62 22 57 82 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1402 ordered_query1531 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 22 62 20 82 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3841 ordered_query4174
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 22 20 68 1 9 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3881 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0394 (by decide +kernel) )) scalar065_10)

theorem coefficient_1187_1497 :
    rowColumnCheck integerGrams directData pair1187 1497 = true :=
  row_decoded_column integerGrams directData pair1187 pair1497 1497 pair_query1497.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1497 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair1497 20 57 27 66 0 0 0 0 0 pair_query1187.permutations pair_query1497.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair1497 1187 1497 22 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1497 holo_map022 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27
    66 57 32 1 34 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 66 27 57 54 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1406 ordered_query1866 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 27 66 20 54 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3846 ordered_query4442
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 66 27 20 32 1 9 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3885 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_1187_1748 :
    rowColumnCheck integerGrams directData pair1187 1748 = true :=
  row_decoded_column integerGrams directData pair1187 pair1748 1748 pair_query1748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1748 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair1748 20 57 34 65 0 0 0 0 0 pair_query1187.permutations pair_query1748.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair1748 1187 1748 22 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1748 holo_map022 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34
    65 57 34 1 24 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0979 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 65 34 57 52 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1405 ordered_query2335 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 34 65 20 52 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3853 ordered_query4375
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 34 20 34 1 9 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0394 (by decide +kernel) )) scalar065_10)

theorem coefficient_1187_1940 :
    rowColumnCheck integerGrams directData pair1187 1940 = true :=
  row_decoded_column integerGrams directData pair1187 pair1940 1940 pair_query1940.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1940 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair1940 20 57 41 54 0 0 0 0 0 pair_query1187.permutations pair_query1940.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair1940 1187 1940 22 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1940 holo_map022 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    41 54 57 3 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1381 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 54 41 57 21 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 54 20 21 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 54 41 20 3 2 24 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3873 ordered_query2767
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )) scalar065_10)

theorem coefficient_1187_2009 :
    rowColumnCheck integerGrams directData pair1187 2009 = true :=
  row_decoded_column integerGrams directData pair1187 pair2009 2009 pair_query2009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair2009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1187 pair2009 20 57 44 51 0 0 0 0 0 pair_query1187.permutations pair_query2009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1187 pair2009 1187 2009 22 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1187 pair_query2009 holo_map022 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    44 51 57 5 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1384 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 51 44 57 19 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 51 20 19 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3863 ordered_query3437
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 44 20 5 2 24 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3870 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )) scalar065_10)

theorem coefficient_1188_0384 :
    rowColumnCheck integerGrams directData pair1188 384 = true :=
  row_decoded_column integerGrams directData pair1188 pair0384 384 pair_query0384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair0384 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1188
    pair0384 20 58 5 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1188.permutations pair_query0384.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1188 pair0384 1188 384 30 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1188 pair_query0384 holo_map030
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 64 58 10 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1345 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 5 58 20 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 64 20 20 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3891
    ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 5 20 10 2 7 2 28 1
    1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3950 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1188_1047 :
    rowColumnCheck integerGrams directData pair1188 1047 = true :=
  row_decoded_column integerGrams directData pair1188 pair1047 1047 pair_query1047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair1047 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1188
    pair1047 20 58 17 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1188.permutations pair_query1047.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1188 pair1047 1188 1047 30 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1188 pair_query1047 holo_map030
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 61 58 12 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1357 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61 17 58 18 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 61 20 18 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3903
    ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 17 20 12 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3947 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1188_1188 :
    rowColumnCheck integerGrams directData pair1188 1188 = true :=
  row_decoded_column integerGrams directData pair1188 pair1188 1188 pair_query1188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair1188 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1188
    pair1188 20 58 20 58 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1188.permutations pair_query1188.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1188 pair1188 1188 1188 30 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1188 pair_query1188 holo_map030
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 58 58 0 0 20 58 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 58
    20 58 30 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1398 ordered_query1398 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 20 58 20 30 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3906
    ordered_query3906 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 20 20 0 0 58 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3944 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3906 (by decide +kernel) )) scalar036_04)

theorem coefficient_1189_0445 :
    rowColumnCheck integerGrams directData pair1189 445 = true :=
  row_decoded_column integerGrams directData pair1189 pair0445 445 pair_query0445.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair0445 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1189
    pair0445 20 59 6 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1189.permutations pair_query0445.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1189 pair0445 1189 445 158 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1189 pair_query0445 holo_map158
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 64 59 138 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1346 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 6 59 20 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 64 20 20 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3959
    ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 6 20 138 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4017 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1189_1096 :
    rowColumnCheck integerGrams directData pair1189 1096 = true :=
  row_decoded_column integerGrams directData pair1189 pair1096 1096 pair_query1096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair1096 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1189
    pair1096 20 59 18 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1189.permutations pair_query1096.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1189 pair1096 1189 1096 158 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1189 pair_query1096 holo_map158
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 61 59 140 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1358 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61 18 59 18 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1265 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 18 61 20 18 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3971
    ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 18 20 140 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4014 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1189_1189 :
    rowColumnCheck integerGrams directData pair1189 1189 = true :=
  row_decoded_column integerGrams directData pair1189 pair1189 1189 pair_query1189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair1189 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1189
    pair1189 20 59 20 59 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1189.permutations pair_query1189.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1189 pair1189 1189 1189 158 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1189 pair_query1189 holo_map158
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 59 59 0 0 20 59 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 59
    20 59 158 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1399 ordered_query1399 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 20 59 20 158 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3973
    ordered_query3973 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 20 20 0 0 59 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4012 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3973 (by decide +kernel) )) scalar036_04)

theorem coefficient_1190_0505 :
    rowColumnCheck integerGrams directData pair1190 505 = true :=
  row_decoded_column integerGrams directData pair1190 pair0505 505 pair_query0505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair0505 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1190
    pair0505 20 60 7 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1190.permutations pair_query0505.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1190 pair0505 1190 505 150 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1190 pair_query0505 holo_map150
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 64 60 130 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1347 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 64 7 60 20 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 64 20 20 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4027
    ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 7 20 130 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4084 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1190_1144 :
    rowColumnCheck integerGrams directData pair1190 1144 = true :=
  row_decoded_column integerGrams directData pair1190 pair1144 1144 pair_query1144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair1144 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1190
    pair1144 20 60 19 61 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1190.permutations pair_query1144.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1190 pair1144 1190 1144 150 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1190 pair_query1144 holo_map150
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 61 60 132 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1359 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61 19 60 18 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 61 20 18 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4039
    ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 19 20 132 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4081 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1190_1190 :
    rowColumnCheck integerGrams directData pair1190 1190 = true :=
  row_decoded_column integerGrams directData pair1190 pair1190 1190 pair_query1190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair1190 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1190
    pair1190 20 60 20 60 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1190.permutations pair_query1190.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1190 pair1190 1190 1190 150 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1190 pair_query1190 holo_map150
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 60 60 0 0 20 60 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1400 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 60
    20 60 150 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1400 ordered_query1400 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 20 60 20 150 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4040
    ordered_query4040 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 20 20 0 0 60 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4080 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4040 (by decide +kernel) )) scalar036_04)

theorem coefficient_1191_0064 :
    rowColumnCheck integerGrams directData pair1191 64 = true :=
  row_decoded_column integerGrams directData pair1191 pair0064 64 pair_query0064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair0064 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1191 pair0064 20 61 0 64 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1191.permutations
    pair_query0064.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair0064 1191 64 18 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query0064 holo_map018 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 64 61 6 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    64 0 61 20 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1404 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 64 20 20 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4087 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 64 0 20 6 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4151 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_1191_0993 :
    rowColumnCheck integerGrams directData pair1191 993 = true :=
  row_decoded_column integerGrams directData pair1191 pair0993 993 pair_query0993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair0993 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1191 pair0993 20 61 16 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1191.permutations
    pair_query0993.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair0993 1191 993 18 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query0993 holo_map018 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 57 61 4 1 14 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1356 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    57 16 61 22 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1397 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 57 20 22 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4103 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 57 16 20 4 1 19 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4144 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0764 (by decide +kernel) )) scalar063_03)

theorem coefficient_1191_1044 :
    rowColumnCheck integerGrams directData pair1191 1044 = true :=
  row_decoded_column integerGrams directData pair1191 pair1044 1044 pair_query1044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1044 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1191 pair1044 20 61 17 58 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1191.permutations
    pair_query1044.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair1044 1191 1044 18 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query1044 holo_map018 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 58 61 12 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1357 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    58 17 61 30 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1398 ordered_query1200 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 17 58 20 30 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4104
    ordered_query3906 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 17 20 12 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4145 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1191_1094 :
    rowColumnCheck integerGrams directData pair1191 1094 = true :=
  row_decoded_column integerGrams directData pair1191 pair1094 1094 pair_query1094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1094 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1191 pair1094 20 61 18 59 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1191.permutations
    pair_query1094.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair1094 1191 1094 18 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query1094 holo_map018 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 59 61 140 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1358 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    59 18 61 158 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1399 ordered_query1267 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 18 59 20 158 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4105
    ordered_query3973 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 18 20 140 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4146 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1191_1143 :
    rowColumnCheck integerGrams directData pair1191 1143 = true :=
  row_decoded_column integerGrams directData pair1191 pair1143 1143 pair_query1143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1143 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1191 pair1143 20 61 19 60 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1191.permutations
    pair_query1143.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair1143 1191 1143 18 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query1143 holo_map018 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 60 61 132 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1359 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    60 19 61 150 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1400 ordered_query1334 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 19 60 20 150 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4106
    ordered_query4040 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 19 20 132 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4147 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1191_1191 :
    rowColumnCheck integerGrams directData pair1191 1191 = true :=
  row_decoded_column integerGrams directData pair1191 pair1191 1191 pair_query1191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1191 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191
    pair1191 20 61 20 61 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1191.permutations pair_query1191.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1191 pair1191 1191 1191 18 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1191 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 61 61 0 0 20 61 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1401 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 61
    20 61 18 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 20 61 20 18 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4107 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 20 20 0 0 61 20 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4148 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4107 (by decide +kernel) )) scalar063_06)

theorem coefficient_1191_1238 :
    rowColumnCheck integerGrams directData pair1191 1238 = true :=
  row_decoded_column integerGrams directData pair1191 pair1238 1238 pair_query1238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1238 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1191 pair1238 20 61 21 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1191.permutations
    pair_query1238.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair1238 1191 1238 18 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query1238 holo_map018 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 62 61 64 1 34 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1361 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 62 21 61 82 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1402 ordered_query1468
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 21 62 20 82 3 10 9 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4108 ordered_query4174 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 21 20 64 1 39 24 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4149 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1584 (by decide +kernel) )) scalar063_00)

theorem coefficient_1191_1284 :
    rowColumnCheck integerGrams directData pair1191 1284 = true :=
  row_decoded_column integerGrams directData pair1191 pair1284 1284 pair_query1284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1284 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1191 pair1284 20 61 22 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1191.permutations
    pair_query1284.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair1284 1191 1284 18 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query1284 holo_map018 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 63 61 68 1 24 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1362 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0999 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 63 22 61 86 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1403 ordered_query1535
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 22 63 20 86 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4109 ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 22 20 68 1 29 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4150 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1194 (by decide +kernel) )) scalar063_00)

theorem coefficient_1191_1331 :
    rowColumnCheck integerGrams directData pair1191 1331 = true :=
  row_decoded_column integerGrams directData pair1191 pair1331 1331 pair_query1331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191 pair1331 20 61 23 66 0 0 0 0 0 pair_query1191.permutations pair_query1331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1191 pair1331 1191 1331 18 2 5 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1331 holo_map018 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23
    66 61 36 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 66 23 61 54 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1406 ordered_query1602 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 23 66 20 54 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4110 ordered_query4442
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 66 23 20 36 2 7 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4153 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1191_1610 :
    rowColumnCheck integerGrams directData pair1191 1610 = true :=
  row_decoded_column integerGrams directData pair1191 pair1610 1610 pair_query1610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1610 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191 pair1610 20 61 30 65 0 0 0 0 0 pair_query1191.permutations pair_query1610.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1191 pair1610 1191 1610 18 2 5 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1610 holo_map018 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30
    65 61 38 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 65 30 61 52 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1405 ordered_query2071 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 30 65 20 52 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4117 ordered_query4375
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 30 20 38 2 7 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4152 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_1191_1830 :
    rowColumnCheck integerGrams directData pair1191 1830 = true :=
  row_decoded_column integerGrams directData pair1191 pair1830 1830 pair_query1830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1830 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191 pair1830 20 61 37 54 0 0 0 0 0 pair_query1191.permutations pair_query1830.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1191 pair1830 1191 1830 18 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1830 holo_map018 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 54 61 7 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query3679 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 54 37 61 21 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 54 20 21 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4124 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 54 37 20 7 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4141 ordered_query2499 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_1191_2005 :
    rowColumnCheck integerGrams directData pair1191 2005 = true :=
  row_decoded_column integerGrams directData pair1191 pair2005 2005 pair_query2005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191 pair2005 20 61 44 47 0 0 0 0 0 pair_query1191.permutations pair_query2005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1191 pair2005 1191 2005 18 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query2005 holo_map018 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 44 47 61 5 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1384 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 47 44 61 23 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 47 20 23 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4131 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 44 20 5 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4134 ordered_query2968 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )) scalar065_10)

theorem coefficient_1191_2036 :
    rowColumnCheck integerGrams directData pair1191 2036 = true :=
  row_decoded_column integerGrams directData pair1191 pair2036 2036 pair_query2036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2036 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1191 pair2036 20 61 45 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1191.permutations
    pair_query2036.permutations (row_hnum_of_cached_queries integerGrams directData pair1191 pair2036 1191 2036 18 2 5 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1191
    pair_query2036 holo_map018 holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 45 56 61 37 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1385 ordered_query3813 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 56 45 61 55 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1396 ordered_query3076 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 56 20 55 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4132 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    56 45 20 37 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4143 ordered_query3035 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_1191_2056 :
    rowColumnCheck integerGrams directData pair1191 2056 = true :=
  row_decoded_column integerGrams directData pair1191 pair2056 2056 pair_query2056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2056 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1191
    pair2056 20 61 46 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1191.permutations pair_query2056.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1191 pair2056 1191 2056 18 2 5 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1191 pair_query2056 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 46 55 61 39 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1386 ordered_query3746 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 55 46 61 53 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1395 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 55 20 53 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4133
    ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 55 46 20 39 3 16 13
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4142 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1192_0790 :
    rowColumnCheck integerGrams directData pair1192 790 = true :=
  row_decoded_column integerGrams directData pair1192 pair0790 790 pair_query0790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair0790 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192 pair0790 20 62 12 64 0 0 0 0 0 pair_query1192.permutations pair_query0790.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1192 pair0790 1192 790 82 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1192 pair_query0790 holo_map082 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    12 64 62 70 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 64 12 62 20 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 64 20 20 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query4308
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 12 20 70 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4218 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1192_0999 :
    rowColumnCheck integerGrams directData pair1192 999 = true :=
  row_decoded_column integerGrams directData pair1192 pair0999 999 pair_query0999.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair0999 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192 pair0999 20 62 16 63 0 0 0 0 0 pair_query1192.permutations pair_query0999.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1192 pair0999 1192 999 82 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1192 pair_query0999 holo_map082 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    16 63 62 4 1 14 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 63 16 62 86 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1403 ordered_query1134 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 16 63 20 86 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4170 ordered_query4241
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 16 20 4 1 29 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4217 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1192_1192 :
    rowColumnCheck integerGrams directData pair1192 1192 = true :=
  row_decoded_column integerGrams directData pair1192 pair1192 1192 pair_query1192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1192 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192
    pair1192 20 62 20 62 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1192.permutations pair_query1192.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1192 pair1192 1192 1192 82 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1192 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 62 62 0 0 20 62 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 62
    20 62 82 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1402 ordered_query1402 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 20 62 20 82 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4174 ordered_query4174 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 20 20 0 0 62 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4216 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4174 (by decide +kernel) )) scalar056_13)

theorem coefficient_1192_1237 :
    rowColumnCheck integerGrams directData pair1192 1237 = true :=
  row_decoded_column integerGrams directData pair1192 pair1237 1237 pair_query1237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1237 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192
    pair1237 20 62 21 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1192.permutations pair_query1237.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1192 pair1237 1192 1237 82 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1237
    holo_map082 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 61 62 64 1 34 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1361 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    61 21 62 18 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 21 61 20 18 2 15 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4175 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 61 21 20 64 1 29 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4215 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1184 (by decide +kernel) )) scalar036_01)

theorem coefficient_1192_1278 :
    rowColumnCheck integerGrams directData pair1192 1278 = true :=
  row_decoded_column integerGrams directData pair1192 pair1278 1278 pair_query1278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1278 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192 pair1278 20 62 22 57 0 0 0 0 0 pair_query1192.permutations pair_query1278.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1192 pair1278 1192 1278 82 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1278 holo_map082 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    22 57 62 68 1 24 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0969 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 57 22 62 22 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query1536 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 22 57 20 22 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4176 ordered_query3839
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 22 20 68 1 19 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4211 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0794 (by decide +kernel) )) scalar065_10)

theorem coefficient_1192_1574 :
    rowColumnCheck integerGrams directData pair1192 1574 = true :=
  row_decoded_column integerGrams directData pair1192 pair1574 1574 pair_query1574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1574 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192
    pair1574 20 62 29 66 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1192.permutations pair_query1574.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1192 pair1574 1192 1574 82 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1574 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 66 62 100 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1369 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 66
    29 62 54 3 5 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1406 ordered_query2005 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 29 66 20 54 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4183 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 66 29 20 100 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4220 ordered_query1963 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_06)

theorem coefficient_1192_1811 :
    rowColumnCheck integerGrams directData pair1192 1811 = true :=
  row_decoded_column integerGrams directData pair1192 pair1811 1811 pair_query1811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1811 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1192 pair1811 20 62 36 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1192.permutations
    pair_query1811.permutations (row_hnum_of_cached_queries integerGrams directData pair1192 pair1811 1192 1811 82 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1192
    pair_query1811 holo_map082 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 65 62 102 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1376 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    65 36 62 52 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1405 ordered_query2474 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 65 20 52 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4190 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 65 36 20 102 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4219 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) )) scalar056_02)

theorem coefficient_1192_1989 :
    rowColumnCheck integerGrams directData pair1192 1989 = true :=
  row_decoded_column integerGrams directData pair1192 pair1989 1989 pair_query1989.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1989 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1192 pair1989 20 62 43 54 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1192.permutations
    pair_query1989.permutations (row_hnum_of_cached_queries integerGrams directData pair1192 pair1989 1192 1989 82 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1192
    pair_query1989 holo_map082 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 54 62 71 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1383 ordered_query3680 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    54 43 62 21 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1394 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 54 20 21 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4197
    ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 54 43 20 71 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4208 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1192_2011 :
    rowColumnCheck integerGrams directData pair1192 2011 = true :=
  row_decoded_column integerGrams directData pair1192 pair2011 2011 pair_query2011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair2011 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1192
    pair2011 20 62 44 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1192.permutations pair_query2011.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1192 pair2011 1192 2011 82 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1192 pair_query2011
    holo_map082 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 53 62 5 2 5 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1384 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53 44 62 87 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1393 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 53 20 87 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4198 ordered_query3571
    mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 44 20 5 2 26 14 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4207 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) )) scalar056_06)

theorem coefficient_1193_0564 :
    rowColumnCheck integerGrams directData pair1193 564 = true :=
  row_decoded_column integerGrams directData pair1193 pair0564 564 pair_query0564.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair0564 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193 pair0564 20 63 8 64 0 0 0 0 0 pair_query1193.permutations pair_query0564.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1193 pair0564 1193 564 86 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1193 pair_query0564 holo_map086 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8
    64 63 66 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 64 8 63 20 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1404 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 64 20 20 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query4308
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 8 20 66 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4285 ordered_query0556 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_1193_0998 :
    rowColumnCheck integerGrams directData pair1193 998 = true :=
  row_decoded_column integerGrams directData pair1193 pair0998 998 pair_query0998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair0998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193 pair0998 20 63 16 62 0 0 0 0 0 pair_query1193.permutations pair_query0998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1193 pair0998 1193 998 86 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1193 pair_query0998 holo_map086 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    16 62 63 4 1 14 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0589 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 62 16 63 82 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1402 ordered_query1135 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 16 62 20 82 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4237 ordered_query4174
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 16 20 4 1 39 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4283 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1193_1193 :
    rowColumnCheck integerGrams directData pair1193 1193 = true :=
  row_decoded_column integerGrams directData pair1193 pair1193 1193 pair_query1193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1193 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193
    pair1193 20 63 20 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1193.permutations pair_query1193.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1193 pair1193 1193 1193 86 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1193 holo_map086
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 63 63 0 0 20 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 63
    20 63 86 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1403 ordered_query1403 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 20 63 20 86 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4241 ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 20 20 0 0 63 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4241 (by decide +kernel) )) scalar056_13)

theorem coefficient_1193_1233 :
    rowColumnCheck integerGrams directData pair1193 1233 = true :=
  row_decoded_column integerGrams directData pair1193 pair1233 1233 pair_query1233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193 pair1233 20 63 21 57 0 0 0 0 0 pair_query1193.permutations pair_query1233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1193 pair1233 1193 1233 86 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1233 holo_map086 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    21 57 63 64 1 34 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1369 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 57 21 63 22 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 57 20 22 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4242 ordered_query3839
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 21 20 64 1 19 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4278 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0784 (by decide +kernel) )) scalar065_10)

theorem coefficient_1193_1282 :
    rowColumnCheck integerGrams directData pair1193 1282 = true :=
  row_decoded_column integerGrams directData pair1193 pair1282 1282 pair_query1282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1282 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193
    pair1282 20 63 22 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1193.permutations pair_query1282.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1193 pair1282 1193 1282 86 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1282
    holo_map086 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 61 63 68 1 24 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1362 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0989 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    61 22 63 18 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1401 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22 61 20 18 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4243 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 61 22 20 68 1 39 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4282 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1594 (by decide +kernel) )) scalar036_01)

theorem coefficient_1193_1536 :
    rowColumnCheck integerGrams directData pair1193 1536 = true :=
  row_decoded_column integerGrams directData pair1193 pair1536 1536 pair_query1536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1536 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1193 pair1536 20 63 28 66 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1193.permutations
    pair_query1536.permutations (row_hnum_of_cached_queries integerGrams directData pair1193 pair1536 1193 1536 86 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1193
    pair_query1536 holo_map086 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 66 63 96 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1368 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 66 28 63 54 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1406 ordered_query1939 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 28 66 20 54 3 10 13 18 1 (-1) 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4249 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 66 28 20 96 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4287 ordered_query1896
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_02)

theorem coefficient_1193_1780 :
    rowColumnCheck integerGrams directData pair1193 1780 = true :=
  row_decoded_column integerGrams directData pair1193 pair1780 1780 pair_query1780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1780 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193
    pair1780 20 63 35 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1193.permutations pair_query1780.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1193 pair1780 1193 1780 86 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1780 holo_map086
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 65 63 98 2 23 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1375 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 65 35 63 52 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1405 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 65 20 52 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4256
    ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 65 35 20 98 2 7 26 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4286 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1193_1965 :
    rowColumnCheck integerGrams directData pair1193 1965 = true :=
  row_decoded_column integerGrams directData pair1193 pair1965 1965 pair_query1965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1965 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1193
    pair1965 20 63 42 54 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1193.permutations pair_query1965.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1193 pair1965 1193 1965 86 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1965
    holo_map086 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 42 54 63 67 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1382 ordered_query3681 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    54 42 63 21 2 5 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1394 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 54 20 21 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4263
    ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 54 42 20 67 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4275 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1193_2010 :
    rowColumnCheck integerGrams directData pair1193 2010 = true :=
  row_decoded_column integerGrams directData pair1193 pair2010 2010 pair_query2010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair2010 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1193 pair2010 20 63 44 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1193.permutations
    pair_query2010.permutations (row_hnum_of_cached_queries integerGrams directData pair1193 pair2010 1193 2010 86 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1193
    pair_query2010 holo_map086 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 52 63 5 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1384 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    52 44 63 83 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1392 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 52 20 83 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4265 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    52 44 20 5 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4273 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0770 (by decide +kernel) )) scalar056_02)

theorem coefficient_1194_0061 :
    rowColumnCheck integerGrams directData pair1194 61 = true :=
  row_decoded_column integerGrams directData pair1194 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0061 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1194 pair0061 20 64 0 61 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1194.permutations
    pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData pair1194 pair0061 1194 61 20 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1194
    pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 61 64 6 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    61 0 64 18 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1401 ordered_query0064 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 61 20 18 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4288 ordered_query4107 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 61 0 20 6 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4349 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1194_0315 :
    rowColumnCheck integerGrams directData pair1194 315 = true :=
  row_decoded_column integerGrams directData pair1194 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0315 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1194 pair0315 20 64 4 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1194.permutations
    pair_query0315.permutations (row_hnum_of_cached_queries integerGrams directData pair1194 pair0315 1194 315 20 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1194
    pair_query0315 holo_map020 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 57 64 2 1 14 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1344 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0569 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 57 4 64 22 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1397 ordered_query0332 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 57 20 22 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4292 ordered_query3839 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 57 4 20 2 1 19 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4345 ordered_query0288 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0764 (by decide +kernel) )) scalar063_03)

theorem coefficient_1194_0378 :
    rowColumnCheck integerGrams directData pair1194 378 = true :=
  row_decoded_column integerGrams directData pair1194 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0378 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1194 pair0378 20 64 5 58 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1194.permutations
    pair_query0378.permutations (row_hnum_of_cached_queries integerGrams directData pair1194 pair0378 1194 378 20 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1194
    pair_query0378 holo_map020 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 58 64 10 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1345 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    58 5 64 30 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1398 ordered_query0399 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 5 58 20 30 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4293
    ordered_query3906 mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 5 20 10 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4346 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1194_0440 :
    rowColumnCheck integerGrams directData pair1194 440 = true :=
  row_decoded_column integerGrams directData pair1194 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0440 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1194 pair0440 20 64 6 59 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1194.permutations
    pair_query0440.permutations (row_hnum_of_cached_queries integerGrams directData pair1194 pair0440 1194 440 20 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1194
    pair_query0440 holo_map020 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 59 64 138 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1346 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    59 6 64 158 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1399 ordered_query0466 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 6 59 20 158 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4294
    ordered_query3973 mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 6 20 138 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4347 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1194_0501 :
    rowColumnCheck integerGrams directData pair1194 501 = true :=
  row_decoded_column integerGrams directData pair1194 pair0501 501 pair_query0501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0501 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1194 pair0501 20 64 7 60 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1194.permutations
    pair_query0501.permutations (row_hnum_of_cached_queries integerGrams directData pair1194 pair0501 1194 501 20 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1194
    pair_query0501 holo_map020 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 60 64 130 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1347 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    60 7 64 150 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1400 ordered_query0533 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 7 60 20 150 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4295
    ordered_query4040 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 7 20 130 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4348 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
