/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch005.coefficient_0348_0910
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0348_0910 :
    rowColumnCheck integerGrams directData pair0348 910 = true :=
  row_decoded_column integerGrams directData pair0348 pair0910 910 pair_query0910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair0910 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0348 pair0910 5 28 15 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0348.permutations
    pair_query0910.permutations (row_hnum_of_cached_queries integerGrams directData pair0348 pair0910 348 910 106 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0348
    pair_query0910 holo_map106 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 25 28 204 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    25 15 28 166 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0360 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 25 5 166 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1891
    ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 15 5 204 2 12 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1901 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0348_1022 :
    rowColumnCheck integerGrams directData pair0348 1022 = true :=
  row_decoded_column integerGrams directData pair0348 pair1022 1022 pair_query1022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair1022 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0348 pair1022 5 28 17 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0348.permutations
    pair_query1022.permutations (row_hnum_of_cached_queries integerGrams directData pair0348 pair1022 348 1022 106 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0348
    pair_query1022 holo_map106 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 36 28 6 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0352 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    36 17 28 108 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0371 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 36 5 108 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1893 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 17 5 6 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_0348_1252 :
    rowColumnCheck integerGrams directData pair0348 1252 = true :=
  row_decoded_column integerGrams directData pair0348 pair1252 1252 pair_query1252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0348 pair1252 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0348
    pair1252 5 28 22 31 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0348.permutations pair_query1252.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0348 pair1252 348 1252 106 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0348 pair_query1252
    holo_map106 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 31 28 78 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0357 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 22 28 36 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0366 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 31 5 36 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 31 22 5 78 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1907 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0349_0094 :
    rowColumnCheck integerGrams directData pair0349 94 = true :=
  row_decoded_column integerGrams directData pair0349 pair0094 94 pair_query0094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349 pair0094 5 29 1 28 0 0 0 0 0 pair_query0349.permutations pair_query0094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0349 pair0094 349 94 110 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0094 holo_map110 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    28 29 4 1 11 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0465 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 28 1 29 106 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query0096 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 1 28 5 106 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1944 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 1 5 4 1 35 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0349_0349 :
    rowColumnCheck integerGrams directData pair0349 349 = true :=
  row_decoded_column integerGrams directData pair0349 pair0349 349 pair_query0349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0349 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349
    pair0349 5 29 5 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0349.permutations pair_query0349.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0349 pair0349 349 349 110 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0349 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 29 29 0 0 5 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 5
    29 110 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0364 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 29 5 110 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1948
    ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 5 5 0 0 29 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1948 (by decide +kernel) )) scalar056_13)

theorem coefficient_0349_0524 :
    rowColumnCheck integerGrams directData pair0349 524 = true :=
  row_decoded_column integerGrams directData pair0349 pair0524 524 pair_query0524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349 pair0524 5 29 8 24 0 0 0 0 0 pair_query0349.permutations pair_query0524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0349 pair0524 349 524 110 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0524 holo_map110 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8
    24 29 72 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 24 8 29 38 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 24 5 38 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 8 5 72 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0349_0581 :
    rowColumnCheck integerGrams directData pair0349 581 = true :=
  row_decoded_column integerGrams directData pair0349 pair0581 581 pair_query0581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349 pair0581 5 29 9 23 0 0 0 0 0 pair_query0349.permutations pair_query0581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0349 pair0581 349 581 110 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0581 holo_map110 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9
    23 29 64 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 9 29 46 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 23 5 46 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1952 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 9 5 64 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0349_0641 :
    rowColumnCheck integerGrams directData pair0349 641 = true :=
  row_decoded_column integerGrams directData pair0349 pair0641 641 pair_query0641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0641 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0349 pair0641 5 29 10 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0349.permutations
    pair_query0641.permutations (row_hnum_of_cached_queries integerGrams directData pair0349 pair0641 349 641 110 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0349
    pair_query0641 holo_map110 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 26 29 192 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    26 10 29 174 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0361 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 26 5 174 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1953
    ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 10 5 192 2 12 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1969 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0349_0696 :
    rowColumnCheck integerGrams directData pair0349 696 = true :=
  row_decoded_column integerGrams directData pair0349 pair0696 696 pair_query0696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0696 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349
    pair0696 5 29 11 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0349.permutations pair_query0696.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0349 pair0696 349 696 110 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0696 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 25 29 200 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 11 29 166 3 4 5 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0360 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 25 5 166 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1954 ordered_query1680
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 11 5 200 2 12 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) )) scalar056_06)

theorem coefficient_0349_0807 :
    rowColumnCheck integerGrams directData pair0349 807 = true :=
  row_decoded_column integerGrams directData pair0349 pair0807 807 pair_query0807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair0807 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349
    pair0807 5 29 13 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0349.permutations pair_query0807.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0349 pair0807 349 807 110 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0349 pair_query0807
    holo_map110 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 27 29 68 1 21 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0865 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    27 13 29 42 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0362 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 27 5 42 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1956
    ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 13 5 68 1 35 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1431
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0349_1021 :
    rowColumnCheck integerGrams directData pair0349 1021 = true :=
  row_decoded_column integerGrams directData pair0349 pair1021 1021 pair_query1021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair1021 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0349
    pair1021 5 29 17 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0349.permutations pair_query1021.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0349 pair1021 349 1021 110 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0349 pair_query1021
    holo_map110 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 35 29 6 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0352 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 17 29 104 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0370 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 35 5 104 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1960 ordered_query2350
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 17 5 6 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0349_1207 :
    rowColumnCheck integerGrams directData pair0349 1207 = true :=
  row_decoded_column integerGrams directData pair0349 pair1207 1207 pair_query1207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0349 pair1207 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0349 pair1207 5 29 21 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0349.permutations
    pair_query1207.permutations (row_hnum_of_cached_queries integerGrams directData pair0349 pair1207 349 1207 110 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0349
    pair_query1207 holo_map110 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 31 29 74 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0356 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 21 29 36 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0366 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 31 5 36 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1964 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 31 21 5 74 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1974 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0350_0100 :
    rowColumnCheck integerGrams directData pair0350 100 = true :=
  row_decoded_column integerGrams directData pair0350 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0100 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350
    pair0100 5 30 1 34 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0350.permutations pair_query0100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0350 pair0100 350 100 44 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0100 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 34 30 4 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 1 30 40 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 34 5 40 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2011
    ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 1 5 4 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0241 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0350_0289 :
    rowColumnCheck integerGrams directData pair0350 289 = true :=
  row_decoded_column integerGrams directData pair0350 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0289 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350
    pair0289 5 30 4 31 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0350.permutations pair_query0289.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0350 pair0289 350 289 44 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0289 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 31 30 8 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 4 30 36 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 31 5 36 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2014
    ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 4 5 8 1 6 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0241 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0350_0350 :
    rowColumnCheck integerGrams directData pair0350 350 = true :=
  row_decoded_column integerGrams directData pair0350 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0350 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0350 pair0350 5 30 5 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0350.permutations
    pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData pair0350 pair0350 350 350 44 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0350
    pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 30 30 0 0 5 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0365 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 30 5 30 44 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0365 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 30 5 44 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2015 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 5 5 0 0 30 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2015 (by decide +kernel) )) scalar036_03)

theorem coefficient_0350_0414 :
    rowColumnCheck integerGrams directData pair0350 414 = true :=
  row_decoded_column integerGrams directData pair0350 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0414 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair0414 5 30 6 33 0 0 0 0 0 pair_query0350.permutations pair_query0414.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair0414 350 414 44 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0414 holo_map044 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 33
    30 128 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 33 6 30 172 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0368 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 33 5 172 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 6 5 128 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0350_0473 :
    rowColumnCheck integerGrams directData pair0350 473 = true :=
  row_decoded_column integerGrams directData pair0350 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0473 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair0473 5 30 7 32 0 0 0 0 0 pair_query0350.permutations pair_query0473.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair0473 350 473 44 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0473 holo_map044 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 32
    30 136 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 32 7 30 164 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0367 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 32 5 164 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 7 5 136 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_0350_0594 :
    rowColumnCheck integerGrams directData pair0350 594 = true :=
  row_decoded_column integerGrams directData pair0350 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0594 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair0594 5 30 9 36 0 0 0 0 0 pair_query0350.permutations pair_query0594.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair0594 350 594 44 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0594 holo_map044 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 36
    30 64 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 9 30 108 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 36 5 108 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 9 5 64 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0350_0815 :
    rowColumnCheck integerGrams directData pair0350 815 = true :=
  row_decoded_column integerGrams directData pair0350 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair0815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair0815 5 30 13 35 0 0 0 0 0 pair_query0350.permutations pair_query0815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair0815 350 815 44 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query0815 holo_map044 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 35
    30 68 1 21 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0856 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 13 30 104 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 35 5 104 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 13 5 68 1 6 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_0350_1013 :
    rowColumnCheck integerGrams directData pair0350 1013 = true :=
  row_decoded_column integerGrams directData pair0350 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair1013 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair1013 5 30 17 27 0 0 0 0 0 pair_query0350.permutations pair_query1013.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair1013 350 1013 44 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query1013 holo_map044 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17
    27 30 6 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 27 17 30 42 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 27 5 42 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 17 5 6 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0350_1154 :
    rowColumnCheck integerGrams directData pair0350 1154 = true :=
  row_decoded_column integerGrams directData pair0350 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0350 pair1154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0350 pair1154 5 30 20 24 0 0 0 0 0 pair_query0350.permutations pair_query1154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0350 pair1154 350 1154 44 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0350 pair_query1154 holo_map044 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20
    24 30 10 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 24 20 30 38 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 24 5 38 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 20 5 10 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0351_0034 :
    rowColumnCheck integerGrams directData pair0351 34 = true :=
  row_decoded_column integerGrams directData pair0351 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0034 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0351 pair0034 5 31 0 34 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0351.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair0034 351 34 36 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 34 31 12 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    34 0 31 40 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0369 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 34 5 40 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2077 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 34 0 5 12 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2111 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0351_0288 :
    rowColumnCheck integerGrams directData pair0351 288 = true :=
  row_decoded_column integerGrams directData pair0351 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0288 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0351 pair0288 5 31 4 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0351.permutations
    pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair0288 351 288 36 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 30 31 8 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    30 4 31 44 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0365 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 30 5 44 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2081
    ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 4 5 8 1 16 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0641
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0351_0351 :
    rowColumnCheck integerGrams directData pair0351 351 = true :=
  row_decoded_column integerGrams directData pair0351 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0351 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351
    pair0351 5 31 5 31 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0351.permutations pair_query0351.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0351 pair0351 351 351 36 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0351 holo_map036 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 31 31 0 0 5 31 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 5 31 36 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 31 5 36 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2082
    ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 5 5 0 0 31 5 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2082 (by decide +kernel) )) scalar063_06)

theorem coefficient_0351_0413 :
    rowColumnCheck integerGrams directData pair0351 413 = true :=
  row_decoded_column integerGrams directData pair0351 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0413 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0351 pair0413 5 31 6 32 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0351.permutations
    pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair0413 351 413 36 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 32 31 128 1 31 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 32 6 31 164 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0367 ordered_query0433 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 32 5 164 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2083 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 32 6 5 128 1 36 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2109 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_0351_0474 :
    rowColumnCheck integerGrams directData pair0351 474 = true :=
  row_decoded_column integerGrams directData pair0351 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0474 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0351 pair0474 5 31 7 33 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0351.permutations
    pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair0474 351 474 36 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 33 31 136 1 21 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 33 7 31 172 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0368 ordered_query0500 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 33 5 172 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2084 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 33 7 5 136 1 26 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2110 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1071 (by decide +kernel) )) scalar063_00)

theorem coefficient_0351_0536 :
    rowColumnCheck integerGrams directData pair0351 536 = true :=
  row_decoded_column integerGrams directData pair0351 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351 pair0536 5 31 8 36 0 0 0 0 0 pair_query0351.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0351 pair0536 351 536 36 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 36
    31 72 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 8 31 108 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 36 5 108 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 8 5 72 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2113 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0351_0761 :
    rowColumnCheck integerGrams directData pair0351 761 = true :=
  row_decoded_column integerGrams directData pair0351 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351 pair0761 5 31 12 35 0 0 0 0 0 pair_query0351.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0351 pair0761 351 761 36 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 35
    31 76 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 12 31 104 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 35 5 104 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2089 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 12 5 76 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0351_0963 :
    rowColumnCheck integerGrams directData pair0351 963 = true :=
  row_decoded_column integerGrams directData pair0351 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351 pair0963 5 31 16 27 0 0 0 0 0 pair_query0351.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0351 pair0963 351 963 36 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 27 31 14 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 27 16 31 42 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 27 5 42 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 16 5 14 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2104 ordered_query1077 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0351_1153 :
    rowColumnCheck integerGrams directData pair0351 1153 = true :=
  row_decoded_column integerGrams directData pair0351 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351 pair1153 5 31 20 23 0 0 0 0 0 pair_query0351.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0351 pair1153 351 1153 36 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    20 23 31 10 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0355 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 20 31 46 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 23 5 46 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2097 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 20 5 10 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2100 ordered_query1345 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0351_1205 :
    rowColumnCheck integerGrams directData pair0351 1205 = true :=
  row_decoded_column integerGrams directData pair0351 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1205 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0351 pair1205 5 31 21 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0351.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair1205 351 1205 36 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 29 31 74 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0356 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    29 21 31 110 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0364 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 29 5 110 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2098 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    29 21 5 74 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2106 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_0351_1249 :
    rowColumnCheck integerGrams directData pair0351 1249 = true :=
  row_decoded_column integerGrams directData pair0351 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1249 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0351
    pair1249 5 31 22 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0351.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0351 pair1249 351 1249 36 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0351 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 28 31 78 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0357 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 22 31 106 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0363 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 28 5 106 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2099 ordered_query1881
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 22 5 78 3 16 13 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2105 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) )) scalar063_01)

theorem coefficient_0351_1932 :
    rowColumnCheck integerGrams directData pair0351 1932 = true :=
  row_decoded_column integerGrams directData pair0351 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair1932 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0351 pair1932 5 31 41 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0351.permutations
    pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair1932 351 1932 36 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 46 31 9 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0376 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    46 41 31 45 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0381 ordered_query2778 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 41 46 5 45 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2118
    ordered_query3087 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 41 5 9 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2123 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0351_2147 :
    rowColumnCheck integerGrams directData pair0351 2147 = true :=
  row_decoded_column integerGrams directData pair0351 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair2147 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0351 pair2147 5 31 51 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0351.permutations
    pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair2147 351 2147 36 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 56 31 25 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0386 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    56 51 31 61 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0391 ordered_query3448 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 51 56 5 61 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2128
    ordered_query3757 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 51 5 25 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2133 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0351_2262 :
    rowColumnCheck integerGrams directData pair0351 2262 = true :=
  row_decoded_column integerGrams directData pair0351 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0351 pair2262 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0351 pair2262 5 31 61 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0351.permutations
    pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData pair0351 pair2262 351 2262 36 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0351
    pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 66 31 24 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0396 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 66 61 31 60 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0401 ordered_query4118 First066Data.first066_mixed_map060
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 61 66 5 60 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2138 ordered_query4427 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 66 61 5 24 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2143 ordered_query4092
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0352_0229 :
    rowColumnCheck integerGrams directData pair0352 229 = true :=
  row_decoded_column integerGrams directData pair0352 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352 pair0229 5 32 3 34 0 0 0 0 0 pair_query0352.permutations pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0352 pair0229 352 229 164 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    34 32 140 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 34 3 32 40 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 34 5 40 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2147 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 3 5 140 2 4 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2178 ordered_query0206 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0352_0291 :
    rowColumnCheck integerGrams directData pair0352 291 = true :=
  row_decoded_column integerGrams directData pair0352 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0291 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352 pair0291 5 32 4 33 0 0 0 0 0 pair_query0352.permutations pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0352 pair0291 352 291 164 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    33 32 8 1 11 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 33 4 32 172 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0368 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 33 5 172 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 4 5 8 1 26 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

theorem coefficient_0352_0352 :
    rowColumnCheck integerGrams directData pair0352 352 = true :=
  row_decoded_column integerGrams directData pair0352 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0352 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352
    pair0352 5 32 5 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0352.permutations pair_query0352.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0352 pair0352 352 352 164 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0352 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 32 32 0 0 5 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 32 5
    32 164 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0367 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 32 5 164 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2149
    ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 5 5 0 0 32 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2149 (by decide +kernel) )) scalar056_13)

theorem coefficient_0352_0412 :
    rowColumnCheck integerGrams directData pair0352 412 = true :=
  row_decoded_column integerGrams directData pair0352 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0412 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352
    pair0412 5 32 6 31 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0352.permutations pair_query0412.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0352 pair0412 352 412 164 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0412
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 31 32 128 1 31 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 6 32 36 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 31 5 36 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2150 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 31 6 5 128 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) )) scalar036_01)

theorem coefficient_0352_0471 :
    rowColumnCheck integerGrams directData pair0352 471 = true :=
  row_decoded_column integerGrams directData pair0352 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0471 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352 pair0471 5 32 7 30 0 0 0 0 0 pair_query0352.permutations pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0352 pair0471 352 471 164 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7
    30 32 136 1 21 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 7 32 44 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 30 5 44 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2151 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 7 5 136 1 16 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) )) scalar065_10)

theorem coefficient_0352_0707 :
    rowColumnCheck integerGrams directData pair0352 707 = true :=
  row_decoded_column integerGrams directData pair0352 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0707 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352
    pair0707 5 32 11 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0352.permutations pair_query0707.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0352 pair0707 352 707 164 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0352 pair_query0707 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 36 32 200 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 11 32 108 3 5 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0371 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 36 5 108 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2155 ordered_query2417
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 11 5 200 2 4 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) )) scalar056_06)

theorem coefficient_0352_0920 :
    rowColumnCheck integerGrams directData pair0352 920 = true :=
  row_decoded_column integerGrams directData pair0352 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair0920 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0352 pair0920 5 32 15 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0352.permutations
    pair_query0920.permutations (row_hnum_of_cached_queries integerGrams directData pair0352 pair0920 352 920 164 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0352
    pair_query0920 holo_map164 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 35 32 204 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    35 15 32 104 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0370 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 35 5 104 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2159
    ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 15 5 204 2 4 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2179 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0352_1110 :
    rowColumnCheck integerGrams directData pair0352 1110 = true :=
  row_decoded_column integerGrams directData pair0352 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair1110 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0352 pair1110 5 32 19 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0352.permutations
    pair_query1110.permutations (row_hnum_of_cached_queries integerGrams directData pair0352 pair1110 352 1110 164 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0352
    pair_query1110 holo_map164 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 27 32 142 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0354 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    27 19 32 42 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0362 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 27 5 42 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2163
    ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 19 5 142 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2171 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0352_1156 :
    rowColumnCheck integerGrams directData pair0352 1156 = true :=
  row_decoded_column integerGrams directData pair0352 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0352 pair1156 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0352
    pair1156 5 32 20 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0352.permutations pair_query1156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0352 pair1156 352 1156 164 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0352 pair_query1156
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 26 32 10 2 2 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0355 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 26 20 32 174 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0361 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 26 5 174 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2164 ordered_query1747
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 20 5 10 2 26 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2170 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) )) scalar056_06)

theorem coefficient_0353_0165 :
    rowColumnCheck integerGrams directData pair0353 165 = true :=
  row_decoded_column integerGrams directData pair0353 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353 pair0165 5 33 2 34 0 0 0 0 0 pair_query0353.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0353 pair0165 353 165 172 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    34 33 132 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 34 2 33 40 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 34 5 40 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2213 ordered_query2283
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 2 5 132 2 4 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2245 ordered_query0139 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0353_0290 :
    rowColumnCheck integerGrams directData pair0353 290 = true :=
  row_decoded_column integerGrams directData pair0353 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353 pair0290 5 33 4 32 0 0 0 0 0 pair_query0353.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0353 pair0290 353 290 172 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    32 33 8 1 11 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 32 4 33 164 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0367 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 32 5 164 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2215 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 4 5 8 1 36 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0353_0353 :
    rowColumnCheck integerGrams directData pair0353 353 = true :=
  row_decoded_column integerGrams directData pair0353 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0353 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353
    pair0353 5 33 5 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0353.permutations pair_query0353.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0353 pair0353 353 353 172 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0353 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 33 33 0 0 5 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 33 5
    33 172 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0368 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 33 5 172 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2216
    ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 5 5 0 0 33 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2216 (by decide +kernel) )) scalar056_13)

theorem coefficient_0353_0411 :
    rowColumnCheck integerGrams directData pair0353 411 = true :=
  row_decoded_column integerGrams directData pair0353 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353 pair0411 5 33 6 30 0 0 0 0 0 pair_query0353.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0353 pair0411 353 411 172 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6
    30 33 128 1 31 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 30 6 33 44 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0365 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 30 5 44 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2217 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 6 5 128 1 16 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0353_0472 :
    rowColumnCheck integerGrams directData pair0353 472 = true :=
  row_decoded_column integerGrams directData pair0353 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0472 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353
    pair0472 5 33 7 31 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0353.permutations pair_query0472.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0353 pair0472 353 472 172 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0472
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 31 33 136 1 21 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0342 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0866 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 7 33 36 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0366 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 31 5 36 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2218 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 31 7 5 136 1 36 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1471 (by decide +kernel) )) scalar036_01)

theorem coefficient_0353_0651 :
    rowColumnCheck integerGrams directData pair0353 651 = true :=
  row_decoded_column integerGrams directData pair0353 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0651 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0353 pair0651 5 33 10 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0353.permutations
    pair_query0651.permutations (row_hnum_of_cached_queries integerGrams directData pair0353 pair0651 353 651 172 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0353
    pair_query0651 holo_map172 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 36 33 192 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    36 10 33 108 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0371 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 36 5 108 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2221
    ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 10 5 192 2 4 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2247 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0353_0868 :
    rowColumnCheck integerGrams directData pair0353 868 = true :=
  row_decoded_column integerGrams directData pair0353 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair0868 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353
    pair0868 5 33 14 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0353.permutations pair_query0868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0353 pair0868 353 868 172 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0353 pair_query0868 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 35 33 196 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 14 33 104 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0370 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 35 5 104 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2225 ordered_query2350
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 14 5 196 2 4 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) )) scalar056_06)

theorem coefficient_0353_1062 :
    rowColumnCheck integerGrams directData pair0353 1062 = true :=
  row_decoded_column integerGrams directData pair0353 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair1062 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0353
    pair1062 5 33 18 27 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0353.permutations pair_query1062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0353 pair1062 353 1062 172 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0353 pair_query1062
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 27 33 134 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0353 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    27 18 33 42 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 27 5 42 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2229
    ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 18 5 134 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2238 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0353_1155 :
    rowColumnCheck integerGrams directData pair0353 1155 = true :=
  row_decoded_column integerGrams directData pair0353 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0353 pair1155 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0353 pair1155 5 33 20 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0353.permutations
    pair_query1155.permutations (row_hnum_of_cached_queries integerGrams directData pair0353 pair1155 353 1155 172 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0353
    pair_query1155 holo_map172 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 25 33 10 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0355 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    25 20 33 166 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0360 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 25 5 166 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2231 ordered_query1680 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    25 20 5 10 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2236 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0767 (by decide +kernel) )) scalar056_02)

theorem coefficient_0354_0031 :
    rowColumnCheck integerGrams directData pair0354 31 = true :=
  row_decoded_column integerGrams directData pair0354 pair0031 31 pair_query0031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0031 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0354 pair0031 5 34 0 31 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0354.permutations
    pair_query0031.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair0031 354 31 40 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query0031 holo_map040 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 31 34 12 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    31 0 34 36 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0366 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 31 5 36 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 31 0 5 12 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2309 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0354_0096 :
    rowColumnCheck integerGrams directData pair0354 96 = true :=
  row_decoded_column integerGrams directData pair0354 pair0096 96 pair_query0096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0096 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0354 pair0096 5 34 1 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0354.permutations
    pair_query0096.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair0096 354 96 40 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query0096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 30 34 4 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0336 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    30 1 34 44 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0365 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 30 5 44 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2279
    ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 1 5 4 1 16 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0641
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0354_0164 :
    rowColumnCheck integerGrams directData pair0354 164 = true :=
  row_decoded_column integerGrams directData pair0354 pair0164 164 pair_query0164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354 pair0164 5 34 2 33 0 0 0 0 0 pair_query0354.permutations pair_query0164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0354 pair0164 354 164 40 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query0164 holo_map040 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 33
    34 132 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 33 2 34 172 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0368 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 33 5 172 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query2216 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 2 5 132 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0354_0227 :
    rowColumnCheck integerGrams directData pair0354 227 = true :=
  row_decoded_column integerGrams directData pair0354 pair0227 227 pair_query0227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354 pair0227 5 34 3 32 0 0 0 0 0 pair_query0354.permutations pair_query0227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0354 pair0227 354 227 40 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query0227 holo_map040 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 32
    34 140 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 32 3 34 164 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0367 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 32 5 164 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2281 ordered_query2149 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 3 5 140 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0354_0354 :
    rowColumnCheck integerGrams directData pair0354 354 = true :=
  row_decoded_column integerGrams directData pair0354 pair0354 354 pair_query0354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0354 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354
    pair0354 5 34 5 34 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0354.permutations pair_query0354.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0354 pair0354 354 354 40 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query0354 holo_map040 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 34 34 0 0 5 34 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 5 34 40 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0369 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 34 5 40 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2283
    ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 5 5 0 0 34 5 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2283 (by decide +kernel) )) scalar063_06)

theorem coefficient_0354_0593 :
    rowColumnCheck integerGrams directData pair0354 593 = true :=
  row_decoded_column integerGrams directData pair0354 pair0593 593 pair_query0593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0593 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0354 pair0593 5 34 9 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0354.permutations
    pair_query0593.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair0593 354 593 40 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query0593 holo_map040 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 35 34 64 1 31 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0344 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 35 9 34 104 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0370 ordered_query0637 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 35 5 104 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2287 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 35 9 5 64 1 36 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2313 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_0354_0816 :
    rowColumnCheck integerGrams directData pair0354 816 = true :=
  row_decoded_column integerGrams directData pair0354 pair0816 816 pair_query0816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0816 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0354 pair0816 5 34 13 36 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0354.permutations
    pair_query0816.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair0816 354 816 40 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query0816 holo_map040 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 36 34 68 1 21 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0348 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 36 13 34 108 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0371 ordered_query0905 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 36 5 108 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2291 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 36 13 5 68 1 26 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2314 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1071 (by decide +kernel) )) scalar063_00)

theorem coefficient_0354_0960 :
    rowColumnCheck integerGrams directData pair0354 960 = true :=
  row_decoded_column integerGrams directData pair0354 pair0960 960 pair_query0960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair0960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354 pair0960 5 34 16 24 0 0 0 0 0 pair_query0354.permutations pair_query0960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0354 pair0960 354 960 40 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query0960 holo_map040 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    16 24 34 14 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 24 16 34 38 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0359 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 24 5 38 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2294 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 16 5 14 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2302 ordered_query1077 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0354_1009 :
    rowColumnCheck integerGrams directData pair0354 1009 = true :=
  row_decoded_column integerGrams directData pair0354 pair1009 1009 pair_query1009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair1009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354 pair1009 5 34 17 23 0 0 0 0 0 pair_query0354.permutations pair_query1009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0354 pair1009 354 1009 40 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query1009 holo_map040 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    17 23 34 6 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0352 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 23 17 34 46 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 23 5 46 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2295 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 17 5 6 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query1144 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0354_1061 :
    rowColumnCheck integerGrams directData pair0354 1061 = true :=
  row_decoded_column integerGrams directData pair0354 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair1061 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0354 pair1061 5 34 18 26 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0354.permutations
    pair_query1061.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair1061 354 1061 40 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query1061 holo_map040 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 18 26 34 134 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0353 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    26 18 34 174 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0361 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 26 5 174 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2296 ordered_query1747 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    26 18 5 134 3 17 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2304 ordered_query1211 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0315 (by decide +kernel) )) scalar063_02)

theorem coefficient_0354_1108 :
    rowColumnCheck integerGrams directData pair0354 1108 = true :=
  row_decoded_column integerGrams directData pair0354 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair1108 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0354
    pair1108 5 34 19 25 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0354.permutations pair_query1108.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0354 pair1108 354 1108 40 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0354 pair_query1108 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 19 25 34 142 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0354 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 25 19 34 166 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0360 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 25 5 166 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2297 ordered_query1680
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 19 5 142 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2303 ordered_query1278 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0354_1851 :
    rowColumnCheck integerGrams directData pair0354 1851 = true :=
  row_decoded_column integerGrams directData pair0354 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair1851 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0354 pair1851 5 34 38 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0354.permutations
    pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair1851 354 1851 40 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 46 34 5 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0373 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    46 38 34 45 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0381 ordered_query2580 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 38 46 5 45 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2316
    ordered_query3087 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 46 38 5 5 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2324 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0354_2096 :
    rowColumnCheck integerGrams directData pair0354 2096 = true :=
  row_decoded_column integerGrams directData pair0354 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair2096 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0354 pair2096 5 34 48 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0354.permutations
    pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair2096 354 2096 40 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 56 34 21 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0383 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    56 48 34 61 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0391 ordered_query3250 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 48 56 5 61 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2326
    ordered_query3757 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 56 48 5 21 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2334 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0354_2241 :
    rowColumnCheck integerGrams directData pair0354 2241 = true :=
  row_decoded_column integerGrams directData pair0354 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0354 pair2241 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0354 pair2241 5 34 58 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0354.permutations
    pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData pair0354 pair2241 354 2241 40 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0354
    pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 66 34 20 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0393 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 66 58 34 60 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0401 ordered_query3920 First066Data.first066_mixed_map060
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 58 66 5 60 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2336 ordered_query4427 First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 66 58 5 20 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2344 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0355_0102 :
    rowColumnCheck integerGrams directData pair0355 102 = true :=
  row_decoded_column integerGrams directData pair0355 pair0102 102 pair_query0102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0355 pair0102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0355 pair0102 5 35 1 36 0 0 0 0 0 pair_query0355.permutations pair_query0102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0355 pair0102 355 102 104 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0355 pair_query0102 holo_map104 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    36 35 4 1 11 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 36 1 35 108 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 36 5 108 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2346 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 1 5 4 1 26 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0072 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
