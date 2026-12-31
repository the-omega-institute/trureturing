/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch003.coefficient_0916_1064
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0916_1064 :
    rowColumnCheck integerGrams directData pair0916 1064 = true :=
  row_decoded_column integerGrams directData pair0916 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair1064 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0916 pair1064 15 31 18 29 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0916.permutations
    pair_query1064.permutations (row_hnum_of_cached_queries integerGrams directData pair0916 pair1064 916 1064 232 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0916
    pair_query1064 holo_map232 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 29 31 74 3 4 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1023 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    29 18 31 162 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1034 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 29 15 162 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2095
    ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 18 15 74 3 16 9 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2106 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0916_1246 :
    rowColumnCheck integerGrams directData pair0916 1246 = true :=
  row_decoded_column integerGrams directData pair0916 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0916 pair1246 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0916
    pair1246 15 31 22 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0916.permutations pair_query1246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0916 pair1246 916 1246 232 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0916 pair_query1246
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 25 31 130 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    25 22 31 106 3 4 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 25 15 106 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2099
    ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 22 15 130 2 27 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2102 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0917_0102 :
    rowColumnCheck integerGrams directData pair0917 102 = true :=
  row_decoded_column integerGrams directData pair0917 pair0102 102 pair_query0102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917 pair0102 15 32 1 36 0 0 0 0 0 pair_query0917.permutations pair_query0102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0917 pair0102 917 102 104 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0102 holo_map104 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 36
    32 200 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 1 32 160 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 36 15 160 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 1 15 200 2 4 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2180 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0917_0355 :
    rowColumnCheck integerGrams directData pair0917 355 = true :=
  row_decoded_column integerGrams directData pair0917 pair0355 355 pair_query0355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0355 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0917 pair0355 15 32 5 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0917.permutations
    pair_query0355.permutations (row_hnum_of_cached_queries integerGrams directData pair0917 pair0355 917 355 104 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0917
    pair_query0355 holo_map104 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 35 32 204 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    35 5 32 164 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1040 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 35 15 164 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2149
    ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 5 15 204 2 4 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2179 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0917_0592 :
    rowColumnCheck integerGrams directData pair0917 592 = true :=
  row_decoded_column integerGrams directData pair0917 pair0592 592 pair_query0592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0592 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917
    pair0592 15 32 9 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0917.permutations pair_query0592.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0917 pair0592 917 592 104 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0592 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 34 32 140 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 9 32 228 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1039 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 34 15 228 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2153 ordered_query2293
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 9 15 140 2 4 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) )) scalar056_06)

theorem coefficient_0917_0757 :
    rowColumnCheck integerGrams directData pair0917 757 = true :=
  row_decoded_column integerGrams directData pair0917 pair0757 757 pair_query0757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0757 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917 pair0757 15 32 12 31 0 0 0 0 0 pair_query0917.permutations pair_query0757.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0917 pair0757 917 757 104 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0757 holo_map104 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12
    31 32 128 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 31 12 32 232 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 31 15 232 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 12 15 128 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_0917_0810 :
    rowColumnCheck integerGrams directData pair0917 810 = true :=
  row_decoded_column integerGrams directData pair0917 pair0810 810 pair_query0810.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0810 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917 pair0810 15 32 13 30 0 0 0 0 0 pair_query0917.permutations pair_query0810.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0917 pair0810 917 810 104 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0810 holo_map104 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13
    30 32 136 1 33 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 13 32 224 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 30 15 224 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2157 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 13 15 136 1 16 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0917_0866 :
    rowColumnCheck integerGrams directData pair0917 866 = true :=
  row_decoded_column integerGrams directData pair0917 pair0866 866 pair_query0866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0866 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917
    pair0866 15 32 14 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0917.permutations pair_query0866.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0917 pair0866 917 866 104 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0866 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 33 32 8 1 33 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 14 32 96 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1038 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 33 15 96 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2158
    ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 14 15 8 1 26 23 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1063
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0917_0917 :
    rowColumnCheck integerGrams directData pair0917 917 = true :=
  row_decoded_column integerGrams directData pair0917 pair0917 917 pair_query0917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair0917 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917
    pair0917 15 32 15 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0917.permutations pair_query0917.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0917 pair0917 917 917 104 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0917 pair_query0917 holo_map104 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 32 32 0 0 15 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 15 32 104 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1037 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 32 15 104 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2159 ordered_query2159
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 15 15 0 0 32 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2159 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0917_1015 :
    rowColumnCheck integerGrams directData pair0917 1015 = true :=
  row_decoded_column integerGrams directData pair0917 pair1015 1015 pair_query1015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair1015 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0917
    pair1015 15 32 17 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0917.permutations pair_query1015.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0917 pair1015 917 1015 104 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0917 pair_query1015 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 29 32 202 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1022 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 17 32 162 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 29 15 162 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1958
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 17 15 202 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2173 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0917_1245 :
    rowColumnCheck integerGrams directData pair0917 1245 = true :=
  row_decoded_column integerGrams directData pair0917 pair1245 1245 pair_query1245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0917 pair1245 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0917 pair1245 15 32 22 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0917.permutations
    pair_query1245.permutations (row_hnum_of_cached_queries integerGrams directData pair0917 pair1245 917 1245 104 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0917
    pair_query1245 holo_map104 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 24 32 130 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    24 22 32 234 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1029 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 24 15 234 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2166 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    24 22 15 130 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2168 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) )) scalar056_02)

theorem coefficient_0918_0036 :
    rowColumnCheck integerGrams directData pair0918 36 = true :=
  row_decoded_column integerGrams directData pair0918 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0036 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0918 pair0036 15 33 0 36 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0918.permutations
    pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair0036 918 36 96 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 36 33 192 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 0 33 160 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1041 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 36 15 160 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 36 0 15 192 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2247 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0918_0293 :
    rowColumnCheck integerGrams directData pair0918 293 = true :=
  row_decoded_column integerGrams directData pair0918 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918 pair0293 15 33 4 35 0 0 0 0 0 pair_query0918.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0918 pair0293 918 293 96 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    35 33 196 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 35 4 33 164 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1040 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 35 15 164 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2215 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 4 15 196 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0918_0534 :
    rowColumnCheck integerGrams directData pair0918 534 = true :=
  row_decoded_column integerGrams directData pair0918 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918 pair0534 15 33 8 34 0 0 0 0 0 pair_query0918.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0918 pair0534 918 534 96 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    34 33 132 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 34 8 33 228 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1039 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 34 15 228 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2219 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 8 15 132 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0918_0756 :
    rowColumnCheck integerGrams directData pair0918 756 = true :=
  row_decoded_column integerGrams directData pair0918 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0756 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0918 pair0756 15 33 12 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0918.permutations
    pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair0756 918 756 96 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 30 33 128 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    30 12 33 224 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1035 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 30 15 224 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2223
    ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 12 15 128 1 16 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0643
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0918_0811 :
    rowColumnCheck integerGrams directData pair0918 811 = true :=
  row_decoded_column integerGrams directData pair0918 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0811 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0918 pair0811 15 33 13 31 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0918.permutations
    pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair0811 918 811 96 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 31 33 136 1 33 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 31 13 33 232 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1036 ordered_query0904 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 31 15 232 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2224 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 31 13 15 136 1 36 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2242 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463 (by decide +kernel) )) scalar063_00)

theorem coefficient_0918_0865 :
    rowColumnCheck integerGrams directData pair0918 865 = true :=
  row_decoded_column integerGrams directData pair0918 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0865 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0918 pair0865 15 33 14 32 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0918.permutations
    pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair0865 918 865 96 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 32 33 8 1 33 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    32 14 33 104 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1037 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 32 15 104 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2225
    ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 14 15 8 1 36 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2243 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0918_0918 :
    rowColumnCheck integerGrams directData pair0918 918 = true :=
  row_decoded_column integerGrams directData pair0918 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0918 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918
    pair0918 15 33 15 33 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0918.permutations pair_query0918.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0918 pair0918 918 918 96 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query0918 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 33 33 0 0 15 33 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 15 33 96 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 33 15 96 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2226
    ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 15 15 0 0 33 15 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2226 (by decide +kernel) )) scalar063_06)

theorem coefficient_0918_0965 :
    rowColumnCheck integerGrams directData pair0918 965 = true :=
  row_decoded_column integerGrams directData pair0918 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918 pair0965 15 33 16 29 0 0 0 0 0 pair_query0918.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0918 pair0965 918 965 96 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 29 33 194 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 29 16 33 162 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 29 15 162 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query1958 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 16 15 194 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2240
    ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0918_1158 :
    rowColumnCheck integerGrams directData pair0918 1158 = true :=
  row_decoded_column integerGrams directData pair0918 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair1158 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0918 pair1158 15 33 20 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0918.permutations
    pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair1158 918 1158 96 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 28 33 198 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1025 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    28 20 33 166 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1033 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 28 15 166 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2231
    ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 20 15 198 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2239 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0918_1203 :
    rowColumnCheck integerGrams directData pair0918 1203 = true :=
  row_decoded_column integerGrams directData pair0918 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair1203 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918
    pair1203 15 33 21 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0918.permutations pair_query1203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0918 pair1203 918 1203 96 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query1203 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 27 33 134 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1026
    ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 21 33 230 3 6 15 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 27 15 230 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2232 ordered_query1824
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 21 15 134 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2238 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_0918_1244 :
    rowColumnCheck integerGrams directData pair0918 1244 = true :=
  row_decoded_column integerGrams directData pair0918 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0918 pair1244 15 33 22 23 0 0 0 0 0 pair_query0918.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0918 pair1244 918 1244 96 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0918 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    22 23 33 130 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 23 22 33 226 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 23 15 226 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2233 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 22 15 130 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2234 ordered_query1489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0918_1981 :
    rowColumnCheck integerGrams directData pair0918 1981 = true :=
  row_decoded_column integerGrams directData pair0918 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair1981 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0918 pair1981 15 33 43 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0918.permutations
    pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair1981 918 1981 96 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 46 33 129 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    46 43 33 225 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1051 ordered_query2914 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 43 46 15 225 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2254
    ordered_query3097 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 46 43 15 129 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2257 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0918_2176 :
    rowColumnCheck integerGrams directData pair0918 2176 = true :=
  row_decoded_column integerGrams directData pair0918 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair2176 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0918 pair2176 15 33 53 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0918.permutations
    pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair2176 918 2176 96 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 56 33 145 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1058 ordered_query3785 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    56 53 33 241 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1061 ordered_query3584 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 53 56 15 241 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2264
    ordered_query3767 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 56 53 15 145 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2267 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0918_2271 :
    rowColumnCheck integerGrams directData pair0918 2271 = true :=
  row_decoded_column integerGrams directData pair0918 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0918 pair2271 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0918 pair2271 15 33 63 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0918.permutations
    pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData pair0918 pair2271 918 2271 96 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0918
    pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 66 33 144 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1068 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 66 63 33 240 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1071 ordered_query4254 First066Data.first066_mixed_map240
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 63 66 15 240 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2274 ordered_query4437 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 66 63 15 144 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2277 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0919_0230 :
    rowColumnCheck integerGrams directData pair0919 230 = true :=
  row_decoded_column integerGrams directData pair0919 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919 pair0230 15 34 3 35 0 0 0 0 0 pair_query0919.permutations pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0919 pair0230 919 230 228 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    35 34 64 1 13 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 35 3 34 164 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1040 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 35 15 164 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2281 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 3 15 64 1 36 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) )) scalar065_10)

theorem coefficient_0919_0477 :
    rowColumnCheck integerGrams directData pair0919 477 = true :=
  row_decoded_column integerGrams directData pair0919 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0477 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919
    pair0477 15 34 7 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0919.permutations pair_query0477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0919 pair0477 919 477 228 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0477
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 36 34 68 1 33 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 7 34 160 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1041 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 36 15 160 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2285 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 36 7 15 68 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) )) scalar036_01)

theorem coefficient_0919_0533 :
    rowColumnCheck integerGrams directData pair0919 533 = true :=
  row_decoded_column integerGrams directData pair0919 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919 pair0533 15 34 8 33 0 0 0 0 0 pair_query0919.permutations pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0919 pair0533 919 533 228 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    33 34 132 2 25 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 8 34 96 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 33 15 96 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 8 15 132 2 13 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2311 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0919_0590 :
    rowColumnCheck integerGrams directData pair0919 590 = true :=
  row_decoded_column integerGrams directData pair0919 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0590 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919
    pair0590 15 34 9 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0919.permutations pair_query0590.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0919 pair0590 919 590 228 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0590
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 32 34 140 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    32 9 34 104 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1037 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 32 15 104 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2287
    ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 9 15 140 2 13 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0919_0646 :
    rowColumnCheck integerGrams directData pair0919 646 = true :=
  row_decoded_column integerGrams directData pair0919 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0646 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0919 pair0646 15 34 10 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0919.permutations
    pair_query0646.permutations (row_hnum_of_cached_queries integerGrams directData pair0919 pair0646 919 646 228 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0919
    pair_query0646 holo_map228 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 31 34 12 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    31 10 34 232 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1036 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 31 15 232 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2288 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    31 10 15 12 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2309 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0386 (by decide +kernel) )) scalar056_02)

theorem coefficient_0919_0701 :
    rowColumnCheck integerGrams directData pair0919 701 = true :=
  row_decoded_column integerGrams directData pair0919 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0701 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919 pair0701 15 34 11 30 0 0 0 0 0 pair_query0919.permutations pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0919 pair0701 919 701 228 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 30 34 4 1 33 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 30 11 34 224 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 30 15 224 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2289 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 11 15 4 1 16 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0919_0919 :
    rowColumnCheck integerGrams directData pair0919 919 = true :=
  row_decoded_column integerGrams directData pair0919 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair0919 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919
    pair0919 15 34 15 34 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0919.permutations pair_query0919.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0919 pair0919 919 919 228 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0919 pair_query0919 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 34 34 0 0 15 34 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34
    15 34 228 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1039 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 34 15 228 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2293
    ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 15 15 0 0 34 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2293 (by decide +kernel) )) scalar056_13)

theorem coefficient_0919_1111 :
    rowColumnCheck integerGrams directData pair0919 1111 = true :=
  row_decoded_column integerGrams directData pair0919 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair1111 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0919
    pair1111 15 34 19 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0919.permutations pair_query1111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0919 pair1111 919 1111 228 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0919 pair_query1111
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 28 34 66 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1024 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    28 19 34 166 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 28 15 166 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2297
    ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 19 15 66 2 27 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2306 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0919_1202 :
    rowColumnCheck integerGrams directData pair0919 1202 = true :=
  row_decoded_column integerGrams directData pair0919 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0919 pair1202 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0919 pair1202 15 34 21 26 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0919.permutations
    pair_query1202.permutations (row_hnum_of_cached_queries integerGrams directData pair0919 pair1202 919 1202 228 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0919
    pair_query1202 holo_map228 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 26 34 134 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1026 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    26 21 34 98 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1031 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 26 15 98 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2299
    ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 21 15 134 3 17 12 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2304 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0920_0229 :
    rowColumnCheck integerGrams directData pair0920 229 = true :=
  row_decoded_column integerGrams directData pair0920 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920 pair0229 15 35 3 34 0 0 0 0 0 pair_query0920.permutations pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0920 pair0229 920 229 164 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 34
    35 64 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 34 3 35 228 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1039 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 34 15 228 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2348 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 3 15 64 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_0920_0291 :
    rowColumnCheck integerGrams directData pair0920 291 = true :=
  row_decoded_column integerGrams directData pair0920 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0291 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920 pair0291 15 35 4 33 0 0 0 0 0 pair_query0920.permutations pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0920 pair0291 920 291 164 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 33
    35 196 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 4 35 96 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 33 15 96 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 4 15 196 2 13 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2378 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0920_0352 :
    rowColumnCheck integerGrams directData pair0920 352 = true :=
  row_decoded_column integerGrams directData pair0920 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0352 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0920 pair0352 15 35 5 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0920.permutations
    pair_query0352.permutations (row_hnum_of_cached_queries integerGrams directData pair0920 pair0352 920 352 164 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0920
    pair_query0352 holo_map164 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 32 35 204 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    32 5 35 104 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1037 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 32 15 104 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2350
    ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 5 15 204 2 13 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2377 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0920_0412 :
    rowColumnCheck integerGrams directData pair0920 412 = true :=
  row_decoded_column integerGrams directData pair0920 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0412 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920
    pair0412 15 35 6 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0920.permutations pair_query0412.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0920 pair0412 920 412 164 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0412 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 31 35 76 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 6 35 232 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1036 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 31 15 232 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2351 ordered_query2092
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 6 15 76 2 13 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2376 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) )) scalar056_06)

theorem coefficient_0920_0471 :
    rowColumnCheck integerGrams directData pair0920 471 = true :=
  row_decoded_column integerGrams directData pair0920 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0471 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920 pair0471 15 35 7 30 0 0 0 0 0 pair_query0920.permutations pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0920 pair0471 920 471 164 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 30
    35 68 1 33 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 30 7 35 224 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 30 15 224 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2352 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 7 15 68 1 16 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0920_0707 :
    rowColumnCheck integerGrams directData pair0920 707 = true :=
  row_decoded_column integerGrams directData pair0920 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0707 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920
    pair0707 15 35 11 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0920.permutations pair_query0707.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0920 pair0707 920 707 164 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0707 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 36 35 4 1 33 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1016 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 11 35 160 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1041 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 36 15 160 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2356
    ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 11 15 4 1 26 23 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1063
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0920_0920 :
    rowColumnCheck integerGrams directData pair0920 920 = true :=
  row_decoded_column integerGrams directData pair0920 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair0920 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920
    pair0920 15 35 15 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0920.permutations pair_query0920.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0920 pair0920 920 920 164 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0920 pair_query0920 holo_map164 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 35 35 0 0 15 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 15 35 164 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1040 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 35 15 164 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2360 ordered_query2360
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 15 15 0 0 35 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2360 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0920_1110 :
    rowColumnCheck integerGrams directData pair0920 1110 = true :=
  row_decoded_column integerGrams directData pair0920 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair1110 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0920 pair1110 15 35 19 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0920.permutations
    pair_query1110.permutations (row_hnum_of_cached_queries integerGrams directData pair0920 pair1110 920 1110 164 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0920
    pair_query1110 holo_map164 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 27 35 66 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1024 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    27 19 35 230 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1032 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 27 15 230 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2364 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    27 19 15 66 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2372 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) )) scalar056_02)

theorem coefficient_0920_1156 :
    rowColumnCheck integerGrams directData pair0920 1156 = true :=
  row_decoded_column integerGrams directData pair0920 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0920 pair1156 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0920
    pair1156 15 35 20 26 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0920.permutations pair_query1156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0920 pair1156 920 1156 164 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0920 pair_query1156 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 26 35 198 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1025 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 20 35 98 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 26 15 98 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1757 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 20 15 198 3 17 12 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2371 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_05)

theorem coefficient_0921_0033 :
    rowColumnCheck integerGrams directData pair0921 33 = true :=
  row_decoded_column integerGrams directData pair0921 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0033 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0921 pair0033 15 36 0 33 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0921.permutations
    pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair0033 921 33 160 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 33 36 192 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 0 36 96 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1038 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 33 15 96 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2412 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 33 0 15 192 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2445 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0921_0098 :
    rowColumnCheck integerGrams directData pair0921 98 = true :=
  row_decoded_column integerGrams directData pair0921 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921 pair0098 15 36 1 32 0 0 0 0 0 pair_query0921.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0921 pair0098 921 98 160 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1
    32 36 200 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 32 1 36 104 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1037 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 32 15 104 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2413 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 1 15 200 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0921_0162 :
    rowColumnCheck integerGrams directData pair0921 162 = true :=
  row_decoded_column integerGrams directData pair0921 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921 pair0162 15 36 2 31 0 0 0 0 0 pair_query0921.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0921 pair0162 921 162 160 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    2 31 36 72 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 31 2 36 232 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 31 15 232 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 2 15 72 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0921_0225 :
    rowColumnCheck integerGrams directData pair0921 225 = true :=
  row_decoded_column integerGrams directData pair0921 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0225 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0921 pair0225 15 36 3 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0921.permutations
    pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair0225 921 225 160 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 30 36 64 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1008 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    30 3 36 224 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1035 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 30 15 224 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2415
    ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 3 15 64 1 16 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0643
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0921_0475 :
    rowColumnCheck integerGrams directData pair0921 475 = true :=
  row_decoded_column integerGrams directData pair0921 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0475 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0921 pair0475 15 36 7 34 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0921.permutations
    pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair0475 921 475 160 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 34 36 68 1 33 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1012 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 34 7 36 228 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1039 ordered_query0505 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 34 15 228 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2419 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 34 7 15 68 1 36 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2446 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463 (by decide +kernel) )) scalar063_00)

theorem coefficient_0921_0706 :
    rowColumnCheck integerGrams directData pair0921 706 = true :=
  row_decoded_column integerGrams directData pair0921 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0706 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0921 pair0706 15 36 11 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0921.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair0706 921 706 160 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 35 36 4 1 33 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1016 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    35 11 36 164 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1040 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 35 15 164 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2423
    ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 11 15 4 1 36 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2447 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0921_0921 :
    rowColumnCheck integerGrams directData pair0921 921 = true :=
  row_decoded_column integerGrams directData pair0921 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0921 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921
    pair0921 15 36 15 36 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0921.permutations pair_query0921.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0921 pair0921 921 921 160 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query0921 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 36 36 0 0 15 36 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36
    15 36 160 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1041 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 15 36 15 160 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2427 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 36 15 15 0 0 36 15 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1020 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2427 (by decide +kernel) )) scalar063_06)

theorem coefficient_0921_0962 :
    rowColumnCheck integerGrams directData pair0921 962 = true :=
  row_decoded_column integerGrams directData pair0921 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921 pair0962 15 36 16 26 0 0 0 0 0 pair_query0921.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0921 pair0962 921 962 160 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    16 26 36 194 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 26 16 36 98 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 26 15 98 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 16 15 194 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2438 ordered_query1087 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0921_1011 :
    rowColumnCheck integerGrams directData pair0921 1011 = true :=
  row_decoded_column integerGrams directData pair0921 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair1011 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0921 pair1011 15 36 17 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0921.permutations
    pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair1011 921 1011 160 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 25 36 202 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1022 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    25 17 36 106 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1030 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 25 15 106 3 17 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2429
    ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 17 15 202 3 17 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2437 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0921_1059 :
    rowColumnCheck integerGrams directData pair0921 1059 = true :=
  row_decoded_column integerGrams directData pair0921 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair1059 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921
    pair1059 15 36 18 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0921.permutations pair_query1059.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0921 pair1059 921 1059 160 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query1059 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 24 36 74 3 4 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1023 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 18 36 234 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 24 15 234 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2430 ordered_query1623
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 18 15 74 3 17 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2436 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_01)

theorem coefficient_0921_1106 :
    rowColumnCheck integerGrams directData pair0921 1106 = true :=
  row_decoded_column integerGrams directData pair0921 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0921 pair1106 15 36 19 23 0 0 0 0 0 pair_query0921.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0921 pair1106 921 1106 160 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0921 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    15 19 23 36 66 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 23 19 36 226 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 23 15 226 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2431 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 19 15 66 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2435 ordered_query1288 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0921_1906 :
    rowColumnCheck integerGrams directData pair0921 1906 = true :=
  row_decoded_column integerGrams directData pair0921 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair1906 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0921 pair1906 15 36 40 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0921.permutations
    pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair1906 921 1906 160 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 46 36 65 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1045 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    46 40 36 225 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1051 ordered_query2716 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 40 46 15 225 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2452
    ordered_query3097 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 40 15 65 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2458 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0921_2131 :
    rowColumnCheck integerGrams directData pair0921 2131 = true :=
  row_decoded_column integerGrams directData pair0921 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair2131 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0921 pair2131 15 36 50 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0921.permutations
    pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair2131 921 2131 160 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 56 36 81 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1055 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    56 50 36 241 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1061 ordered_query3386 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 50 56 15 241 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2462
    ordered_query3767 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 50 15 81 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2468 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0921_2256 :
    rowColumnCheck integerGrams directData pair0921 2256 = true :=
  row_decoded_column integerGrams directData pair0921 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0921 pair2256 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0921 pair2256 15 36 60 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0921.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair0921 pair2256 921 2256 160 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0921
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 66 36 80 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1065 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 66 60 36 240 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1071 ordered_query4056 First066Data.first066_mixed_map240
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 60 66 15 240 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2472 ordered_query4437 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 66 60 15 80 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2478 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0922_0238 :
    rowColumnCheck integerGrams directData pair0922 238 = true :=
  row_decoded_column integerGrams directData pair0922 pair0238 238 pair_query0238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0238 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922
    pair0238 15 37 3 43 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0922.permutations pair_query0238.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0922 pair0238 922 238 193 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0238 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 43 37 64 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 3 37 129 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1048 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 3 43 15 129 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2482 ordered_query2896 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 3 15 64 1 7 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0283 (by decide +kernel) )) scalar036_02)

theorem coefficient_0922_0483 :
    rowColumnCheck integerGrams directData pair0922 483 = true :=
  row_decoded_column integerGrams directData pair0922 pair0483 483 pair_query0483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0483 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair0483 15 37 7 42 0 0 0 0 0 pair_query0922.permutations pair_query0483.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair0483 922 483 193 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0483 holo_map193 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    42 37 68 1 33 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 42 7 37 133 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1047 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 42 15 133 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2486 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 7 15 68 1 7 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0922_0712 :
    rowColumnCheck integerGrams directData pair0922 712 = true :=
  row_decoded_column integerGrams directData pair0922 pair0712 712 pair_query0712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0712 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair0712 15 37 11 41 0 0 0 0 0 pair_query0922.permutations pair_query0712.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair0712 922 712 193 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0712 holo_map193 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 41 37 4 1 33 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 41 11 37 197 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1046 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 11 41 15 197 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2490 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 11 15 4 1 7 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0922_0766 :
    rowColumnCheck integerGrams directData pair0922 766 = true :=
  row_decoded_column integerGrams directData pair0922 pair0766 766 pair_query0766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0766 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922
    pair0766 15 37 12 40 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0922.permutations pair_query0766.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0922 pair0766 922 766 193 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0766 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 40 37 128 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 12 37 65 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1045 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 12 40 15 65 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2695 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 12 15 128 1 7 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0283 (by decide +kernel) )) scalar036_02)

theorem coefficient_0922_0819 :
    rowColumnCheck integerGrams directData pair0922 819 = true :=
  row_decoded_column integerGrams directData pair0922 pair0819 819 pair_query0819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair0819 15 37 13 39 0 0 0 0 0 pair_query0922.permutations pair_query0819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair0819 922 819 193 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0819 holo_map193 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 39 37 136 1 33 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 39 13 37 73 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1044 ordered_query0908 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 39 15 73 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2492 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 13 15 136 1 7 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0922_0871 :
    rowColumnCheck integerGrams directData pair0922 871 = true :=
  row_decoded_column integerGrams directData pair0922 pair0871 871 pair_query0871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0871 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair0871 15 37 14 38 0 0 0 0 0 pair_query0922.permutations pair_query0871.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair0871 922 871 193 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query0871 holo_map193 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 38 37 8 1 33 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 38 14 37 201 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 38 15 201 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2493 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 14 15 8 1 7 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0922_0922 :
    rowColumnCheck integerGrams directData pair0922 922 = true :=
  row_decoded_column integerGrams directData pair0922 pair0922 922 pair_query0922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair0922 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0922 pair0922 15 37 15 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0922.permutations
    pair_query0922.permutations (row_hnum_of_cached_queries integerGrams directData pair0922 pair0922 922 922 193 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0922
    pair_query0922 holo_map193 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 37 37 0 0 15 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1042 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 37 15 37 193 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1042 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 37 15 193 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2494 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 15 15 0 0 37 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2494 (by decide +kernel) )) scalar036_03)

theorem coefficient_0922_2138 :
    rowColumnCheck integerGrams directData pair0922 2138 = true :=
  row_decoded_column integerGrams directData pair0922 pair2138 2138 pair_query2138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair2138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair2138 15 37 50 63 0 0 0 0 0 pair_query0922.permutations pair_query2138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair2138 922 2138 193 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query2138 holo_map193 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50
    63 37 81 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 50 37 144 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 50 63 15 144 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2529 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 50 15 81 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2542 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0922_2180 :
    rowColumnCheck integerGrams directData pair0922 2180 = true :=
  row_decoded_column integerGrams directData pair0922 pair2180 2180 pair_query2180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0922 pair2180 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0922 pair2180 15 37 53 60 0 0 0 0 0 pair_query0922.permutations pair_query2180.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0922 pair2180 922 2180 193 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0922 pair_query2180 holo_map193 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53
    60 37 145 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 53 37 80 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 60 15 80 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2532 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 60 53 15 145 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2539 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0923_0174 :
    rowColumnCheck integerGrams directData pair0923 174 = true :=
  row_decoded_column integerGrams directData pair0923 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923 pair0174 15 38 2 43 0 0 0 0 0 pair_query0923.permutations pair_query0174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0923 pair0174 923 174 201 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0174 holo_map201 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    43 38 72 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 43 2 38 129 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query0172 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 2 43 15 129 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2548 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 2 15 72 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0923_0423 :
    rowColumnCheck integerGrams directData pair0923 423 = true :=
  row_decoded_column integerGrams directData pair0923 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0423 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0923
    pair0423 15 38 6 42 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0923.permutations pair_query0423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0923 pair0423 923 423 201 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0423
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 42 38 76 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    42 6 38 133 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1047 ordered_query0440 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 42 15 133 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2552
    ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 6 15 76 2 5 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0923_0656 :
    rowColumnCheck integerGrams directData pair0923 656 = true :=
  row_decoded_column integerGrams directData pair0923 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0656 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0923 pair0656 15 38 10 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0923.permutations
    pair_query0656.permutations (row_hnum_of_cached_queries integerGrams directData pair0923 pair0656 923 656 201 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0923
    pair_query0656 holo_map201 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 41 38 12 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    41 10 38 197 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1046 ordered_query0708 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 10 41 15 197 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2556 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    41 10 15 12 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2587 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0162 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
