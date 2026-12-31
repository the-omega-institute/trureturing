/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch006.coefficient_0828_1972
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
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

theorem coefficient_0828_1972 :
    rowColumnCheck integerGrams directData pair0828 1972 = true :=
  row_decoded_column integerGrams directData pair0828 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1972 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0828 pair1972 13 48 42 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0828.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair0828 pair1972 828 1972 81 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0828
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 61 48 13 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0913 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    61 42 48 92 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0932 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 61 13 92 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3258 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    61 42 13 13 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3277 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0828_1992 :
    rowColumnCheck integerGrams directData pair0828 1992 = true :=
  row_decoded_column integerGrams directData pair0828 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0828 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0828 pair1992 13 48 43 57 0 0 0 0 0 pair_query0828.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0828 pair1992 828 1992 81 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0828 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    43 57 48 9 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0914 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 57 43 48 88 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 57 13 88 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3259 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 43 13 9 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3273 ordered_query2894 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0829_0248 :
    rowColumnCheck integerGrams directData pair0829 248 = true :=
  row_decoded_column integerGrams directData pair0829 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829 pair0248 13 49 3 53 0 0 0 0 0 pair_query0829.permutations pair_query0248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0829 pair0248 829 248 209 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0248 holo_map209 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3
    53 49 200 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 53 3 49 25 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 53 13 25 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 3 13 200 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0829_0493 :
    rowColumnCheck integerGrams directData pair0829 493 = true :=
  row_decoded_column integerGrams directData pair0829 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0493 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829
    pair0493 13 49 7 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0829.permutations pair_query0493.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0829 pair0493 829 493 209 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0493
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 52 49 204 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0878 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 7 49 29 3 6 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0923 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 52 13 29 3 9 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3290
    ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 7 13 204 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0829_0722 :
    rowColumnCheck integerGrams directData pair0829 722 = true :=
  row_decoded_column integerGrams directData pair0829 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0722 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0829 pair0722 13 49 11 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0829.permutations
    pair_query0722.permutations (row_hnum_of_cached_queries integerGrams directData pair0829 pair0722 829 722 209 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0829
    pair_query0722 holo_map209 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 51 49 140 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    51 11 49 93 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0922 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 51 13 93 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3294
    ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 11 13 140 2 6 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3334 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0829_0776 :
    rowColumnCheck integerGrams directData pair0829 776 = true :=
  row_decoded_column integerGrams directData pair0829 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0776 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829 pair0776 13 49 12 50 0 0 0 0 0 pair_query0829.permutations pair_query0776.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0829 pair0776 829 776 209 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0776 holo_map209 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 50 49 8 1 13 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 50 12 49 217 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0921 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 50 13 217 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 12 13 8 1 28 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1123 (by decide +kernel) )) scalar065_10)

theorem coefficient_0829_0829 :
    rowColumnCheck integerGrams directData pair0829 829 = true :=
  row_decoded_column integerGrams directData pair0829 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0829 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829
    pair0829 13 49 13 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0829.permutations pair_query0829.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0829 pair0829 829 829 209 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0829 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 49 49 0 0 13 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0920 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49
    13 49 209 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0920 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 49 13 209 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3296
    ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 13 13 0 0 49 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3296 (by decide +kernel) )) scalar056_13)

theorem coefficient_0829_0881 :
    rowColumnCheck integerGrams directData pair0829 881 = true :=
  row_decoded_column integerGrams directData pair0829 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0881 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829
    pair0881 13 49 14 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0829.permutations pair_query0881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0829 pair0881 829 881 209 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0881
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 48 49 128 1 33 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0885 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    48 14 49 81 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0919 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 48 13 81 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3297
    ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 14 13 128 1 28 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1143
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0829_0932 :
    rowColumnCheck integerGrams directData pair0829 932 = true :=
  row_decoded_column integerGrams directData pair0829 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair0932 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829 pair0932 13 49 15 47 0 0 0 0 0 pair_query0829.permutations pair_query0932.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0829 pair0932 829 932 209 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0829 pair_query0932 holo_map209 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    15 47 49 136 1 23 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 47 15 49 89 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 47 13 89 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3298 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 15 13 136 1 18 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0753 (by decide +kernel) )) scalar065_10)

theorem coefficient_0829_1923 :
    rowColumnCheck integerGrams directData pair0829 1923 = true :=
  row_decoded_column integerGrams directData pair0829 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair1923 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0829
    pair1923 13 49 40 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0829.permutations pair_query1923.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0829 pair1923 829 1923 209 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0829 pair_query1923
    holo_map209 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 63 49 201 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0911 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    63 40 49 24 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0934 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 63 13 24 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3323 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 63 40 13 201 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3346 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_0829_1995 :
    rowColumnCheck integerGrams directData pair0829 1995 = true :=
  row_decoded_column integerGrams directData pair0829 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0829 pair1995 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0829 pair1995 13 49 43 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0829.permutations
    pair_query1995.permutations (row_hnum_of_cached_queries integerGrams directData pair0829 pair1995 829 1995 209 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0829
    pair_query1995 holo_map209 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 60 49 9 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0914 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    60 43 49 216 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0931 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 60 13 216 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3326 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    60 43 13 9 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3343 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0830_0184 :
    rowColumnCheck integerGrams directData pair0830 184 = true :=
  row_decoded_column integerGrams directData pair0830 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830 pair0184 13 50 2 53 0 0 0 0 0 pair_query0830.permutations pair_query0184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0830 pair0184 830 184 217 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0184 holo_map217 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2
    53 50 192 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 53 2 50 25 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0924 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 53 13 25 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 2 13 192 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0830_0433 :
    rowColumnCheck integerGrams directData pair0830 433 = true :=
  row_decoded_column integerGrams directData pair0830 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0433 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0830 pair0433 13 50 6 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0830.permutations
    pair_query0433.permutations (row_hnum_of_cached_queries integerGrams directData pair0830 pair0433 830 433 217 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0830
    pair_query0433 holo_map217 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 52 50 196 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 6 50 29 3 6 3 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0923 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 52 13 29 3 10 12 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3356
    ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 6 13 196 2 6 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3402 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0830_0666 :
    rowColumnCheck integerGrams directData pair0830 666 = true :=
  row_decoded_column integerGrams directData pair0830 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0666 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830
    pair0666 13 50 10 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0830.permutations pair_query0666.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0830 pair0666 830 666 217 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0666
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 51 50 132 2 27 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0881 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    51 10 50 93 3 6 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0922 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 51 13 93 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3360
    ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 10 13 132 2 6 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0190
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0830_0775 :
    rowColumnCheck integerGrams directData pair0830 775 = true :=
  row_decoded_column integerGrams directData pair0830 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0775 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830 pair0775 13 50 12 49 0 0 0 0 0 pair_query0830.permutations pair_query0775.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0830 pair0775 830 775 217 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0775 holo_map217 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    12 49 50 8 1 13 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 49 12 50 209 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0920 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 49 13 209 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 12 13 8 1 38 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0817 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1523 (by decide +kernel) )) scalar065_10)

theorem coefficient_0830_0830 :
    rowColumnCheck integerGrams directData pair0830 830 = true :=
  row_decoded_column integerGrams directData pair0830 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0830 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830
    pair0830 13 50 13 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0830.permutations pair_query0830.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0830 pair0830 830 830 217 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0830 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 50 50 0 0 13 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0921 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50
    13 50 217 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0921 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 50 13 217 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3363
    ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 13 13 0 0 50 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3363 (by decide +kernel) )) scalar056_13)

theorem coefficient_0830_0880 :
    rowColumnCheck integerGrams directData pair0830 880 = true :=
  row_decoded_column integerGrams directData pair0830 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830 pair0880 13 50 14 47 0 0 0 0 0 pair_query0830.permutations pair_query0880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0830 pair0880 830 880 217 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0880 holo_map217 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    14 47 50 128 1 33 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1328 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 47 14 50 89 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 47 13 89 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 14 13 128 1 18 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0743 (by decide +kernel) )) scalar065_10)

theorem coefficient_0830_0933 :
    rowColumnCheck integerGrams directData pair0830 933 = true :=
  row_decoded_column integerGrams directData pair0830 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair0933 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830
    pair0933 13 50 15 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0830.permutations pair_query0933.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0830 pair0933 830 933 217 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0830 pair_query0933
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 48 50 136 1 23 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0886 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    48 15 50 81 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0919 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 48 13 81 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3365
    ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 15 13 136 1 38 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3398 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1553
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0830_1896 :
    rowColumnCheck integerGrams directData pair0830 1896 = true :=
  row_decoded_column integerGrams directData pair0830 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair1896 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0830 pair1896 13 50 39 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0830.permutations
    pair_query1896.permutations (row_hnum_of_cached_queries integerGrams directData pair0830 pair1896 830 1896 217 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0830
    pair_query1896 holo_map217 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 63 50 193 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0910 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    63 39 50 24 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0934 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 63 13 24 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3389 ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 63 39 13 193 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3413 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0830_1994 :
    rowColumnCheck integerGrams directData pair0830 1994 = true :=
  row_decoded_column integerGrams directData pair0830 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0830 pair1994 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0830
    pair1994 13 50 43 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0830.permutations pair_query1994.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0830 pair1994 830 1994 217 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0830 pair_query1994
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 43 59 50 9 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0914 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 59 43 50 208 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0930 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 59 13 208 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3393 ordered_query3966
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 43 13 9 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3409 ordered_query2894 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0831_0118 :
    rowColumnCheck integerGrams directData pair0831 118 = true :=
  row_decoded_column integerGrams directData pair0831 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831 pair0118 13 51 1 52 0 0 0 0 0 pair_query0831.permutations pair_query0118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0831 pair0118 831 118 93 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0118 holo_map093 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1
    52 51 64 1 11 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 52 1 51 29 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0923 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 52 13 29 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 1 13 64 1 38 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1521 (by decide +kernel) )) scalar065_10)

theorem coefficient_0831_0373 :
    rowColumnCheck integerGrams directData pair0831 373 = true :=
  row_decoded_column integerGrams directData pair0831 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0373 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831
    pair0373 13 51 5 53 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0831.permutations pair_query0373.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0831 pair0373 831 373 93 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0373
    holo_map093 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 53 51 68 1 31 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0876 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    53 5 51 25 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0924 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 53 13 25 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3422
    ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 5 13 68 1 28 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0831_0548 :
    rowColumnCheck integerGrams directData pair0831 548 = true :=
  row_decoded_column integerGrams directData pair0831 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0548 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831 pair0548 13 51 8 48 0 0 0 0 0 pair_query0831.permutations pair_query0548.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0831 pair0548 831 548 93 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0548 holo_map093 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8
    48 51 12 2 25 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 48 8 51 81 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 48 13 81 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 8 13 12 2 15 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0549 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0831_0605 :
    rowColumnCheck integerGrams directData pair0831 605 = true :=
  row_decoded_column integerGrams directData pair0831 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831 pair0605 13 51 9 47 0 0 0 0 0 pair_query0831.permutations pair_query0605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0831 pair0605 831 605 93 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0605 holo_map093 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    47 51 4 1 31 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 47 9 51 89 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 47 13 89 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 9 13 4 1 18 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

theorem coefficient_0831_0665 :
    rowColumnCheck integerGrams directData pair0831 665 = true :=
  row_decoded_column integerGrams directData pair0831 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0665 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831
    pair0665 13 51 10 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0831.permutations pair_query0665.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0831 pair0665 831 665 93 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0665 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 50 51 132 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0881 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 10 51 217 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0921 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 50 13 217 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3427 ordered_query3363
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 10 13 132 2 15 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0442
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0831_0720 :
    rowColumnCheck integerGrams directData pair0831 720 = true :=
  row_decoded_column integerGrams directData pair0831 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0720 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0831 pair0720 13 51 11 49 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0831.permutations
    pair_query0720.permutations (row_hnum_of_cached_queries integerGrams directData pair0831 pair0720 831 720 93 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0831
    pair_query0720 holo_map093 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 49 51 140 2 26 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0882 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    49 11 51 209 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0920 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 49 13 209 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3428 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    49 11 13 140 2 15 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3466 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0443 (by decide +kernel) )) scalar056_02)

theorem coefficient_0831_0831 :
    rowColumnCheck integerGrams directData pair0831 831 = true :=
  row_decoded_column integerGrams directData pair0831 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair0831 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831
    pair0831 13 51 13 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0831.permutations pair_query0831.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0831 pair0831 831 831 93 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0831 pair_query0831 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 51 51 0 0 13 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0884 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0922 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51
    13 51 93 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0922 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 51 13 93 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3430
    ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 13 13 0 0 51 13 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3430 (by decide +kernel) )) scalar056_13)

theorem coefficient_0831_1867 :
    rowColumnCheck integerGrams directData pair0831 1867 = true :=
  row_decoded_column integerGrams directData pair0831 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair1867 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0831 pair1867 13 51 38 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0831.permutations
    pair_query1867.permutations (row_hnum_of_cached_queries integerGrams directData pair0831 pair1867 831 1867 93 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0831
    pair_query1867 holo_map093 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 62 51 65 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0909 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    62 38 51 28 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0933 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 62 13 28 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3455
    ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 38 13 65 2 23 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3479 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0831_1969 :
    rowColumnCheck integerGrams directData pair0831 1969 = true :=
  row_decoded_column integerGrams directData pair0831 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0831 pair1969 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0831
    pair1969 13 51 42 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0831.permutations pair_query1969.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0831 pair1969 831 1969 93 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0831 pair_query1969
    holo_map093 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 42 58 51 13 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0913 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    58 42 51 80 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0929 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 58 13 80 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3459 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 58 42 13 13 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3475 ordered_query2827 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_0832_0117 :
    rowColumnCheck integerGrams directData pair0832 117 = true :=
  row_decoded_column integerGrams directData pair0832 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832 pair0117 13 52 1 51 0 0 0 0 0 pair_query0832.permutations pair_query0117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0832 pair0117 832 117 29 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0117 holo_map029 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 51
    52 64 1 11 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0478 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 51 1 52 93 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0922 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 51 13 93 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 1 13 64 1 28 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0832_0306 :
    rowColumnCheck integerGrams directData pair0832 306 = true :=
  row_decoded_column integerGrams directData pair0832 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0306 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832 pair0306 13 52 4 48 0 0 0 0 0 pair_query0832.permutations pair_query0306.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0832 pair0306 832 306 29 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0306 holo_map029 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 48
    52 76 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0875 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 48 4 52 81 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0919 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 48 13 81 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 4 13 76 2 15 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0281 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0832_0367 :
    rowColumnCheck integerGrams directData pair0832 367 = true :=
  row_decoded_column integerGrams directData pair0832 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0367 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832 pair0367 13 52 5 47 0 0 0 0 0 pair_query0832.permutations pair_query0367.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0832 pair0367 832 367 29 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0367 holo_map029 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 47
    52 68 1 31 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 47 5 52 89 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0918 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 47 13 89 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 5 13 68 1 18 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

theorem coefficient_0832_0431 :
    rowColumnCheck integerGrams directData pair0832 431 = true :=
  row_decoded_column integerGrams directData pair0832 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0431 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0832 pair0431 13 52 6 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0832.permutations
    pair_query0431.permutations (row_hnum_of_cached_queries integerGrams directData pair0832 pair0431 832 431 29 3 6 3 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0832
    pair_query0431 holo_map029 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 50 52 196 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0877 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    50 6 52 217 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0921 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 50 13 217 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3490 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    50 6 13 196 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3534 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0442 (by decide +kernel) )) scalar056_02)

theorem coefficient_0832_0490 :
    rowColumnCheck integerGrams directData pair0832 490 = true :=
  row_decoded_column integerGrams directData pair0832 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0490 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832
    pair0490 13 52 7 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0832.permutations pair_query0490.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0832 pair0490 832 490 29 3 6 4 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0490 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 49 52 204 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0878 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 49 7 52 209 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0920 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 49 13 209 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3491 ordered_query3296
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 7 13 204 2 15 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) )) scalar056_06)

theorem coefficient_0832_0611 :
    rowColumnCheck integerGrams directData pair0832 611 = true :=
  row_decoded_column integerGrams directData pair0832 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0611 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832
    pair0611 13 52 9 53 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0832.permutations pair_query0611.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0832 pair0611 832 611 29 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0611 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 53 52 4 1 31 38 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0880 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 9 52 25 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0924 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 53 13 25 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3493 ordered_query3564 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 9 13 4 1 28 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141 (by decide +kernel) )) scalar036_01)

theorem coefficient_0832_0832 :
    rowColumnCheck integerGrams directData pair0832 832 = true :=
  row_decoded_column integerGrams directData pair0832 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair0832 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832
    pair0832 13 52 13 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0832.permutations pair_query0832.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0832 pair0832 832 832 29 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0832 pair_query0832 holo_map029 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 52 52 0 0 13 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0923 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 52 13 52 29 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0923 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 52 13 29 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3497 ordered_query3497
    mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 13 13 0 0 52 13 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3497 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0832_1866 :
    rowColumnCheck integerGrams directData pair0832 1866 = true :=
  row_decoded_column integerGrams directData pair0832 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair1866 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0832
    pair1866 13 52 38 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0832.permutations pair_query1866.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0832 pair1866 832 1866 29 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0832 pair_query1866 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 38 61 52 65 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0909 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 38 52 92 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0932 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 61 13 92 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3522 ordered_query4100
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 38 13 65 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3545 ordered_query2559 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0832_1944 :
    rowColumnCheck integerGrams directData pair0832 1944 = true :=
  row_decoded_column integerGrams directData pair0832 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0832 pair1944 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0832 pair1944 13 52 41 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0832.permutations
    pair_query1944.permutations (row_hnum_of_cached_queries integerGrams directData pair0832 pair1944 832 1944 29 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0832
    pair_query1944 holo_map029 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 58 52 77 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0912 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    58 41 52 80 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0929 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 58 13 80 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3525 ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 58 41 13 77 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3542 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0833_0048 :
    rowColumnCheck integerGrams directData pair0833 48 = true :=
  row_decoded_column integerGrams directData pair0833 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0048 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0833 pair0048 13 53 0 48 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0833.permutations
    pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair0048 833 48 25 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 48 53 72 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0871 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    48 0 53 81 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0919 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 48 13 81 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 0 13 72 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3599 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0833_0113 :
    rowColumnCheck integerGrams directData pair0833 113 = true :=
  row_decoded_column integerGrams directData pair0833 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0113 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0833 pair0113 13 53 1 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0833.permutations
    pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair0113 833 113 25 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 47 53 64 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0872 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    47 1 53 89 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0918 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 47 13 89 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3552
    ordered_query3162 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 1 13 64 1 18 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0833_0181 :
    rowColumnCheck integerGrams directData pair0833 181 = true :=
  row_decoded_column integerGrams directData pair0833 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833 pair0181 13 53 2 50 0 0 0 0 0 pair_query0833.permutations pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0833 pair0181 833 181 25 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 50
    53 192 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 50 2 53 217 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0921 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 50 13 217 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 2 13 192 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0147 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_0833_0244 :
    rowColumnCheck integerGrams directData pair0833 244 = true :=
  row_decoded_column integerGrams directData pair0833 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833 pair0244 13 53 3 49 0 0 0 0 0 pair_query0833.permutations pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0833 pair0244 833 244 25 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 49
    53 200 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 49 3 53 209 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0920 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 49 13 209 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query3296 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 3 13 200 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0214 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_0833_0371 :
    rowColumnCheck integerGrams directData pair0833 371 = true :=
  row_decoded_column integerGrams directData pair0833 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0371 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0833 pair0371 13 53 5 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0833.permutations
    pair_query0371.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair0371 833 371 25 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query0371 holo_map025 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 51 53 68 1 31 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0876 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 51 5 53 93 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0922 ordered_query0388 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 51 13 93 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3556 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 51 5 13 68 1 38 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3602 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_0833_0610 :
    rowColumnCheck integerGrams directData pair0833 610 = true :=
  row_decoded_column integerGrams directData pair0833 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0610 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0833 pair0610 13 53 9 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0833.permutations
    pair_query0610.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair0610 833 610 25 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query0610 holo_map025 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 52 53 4 1 31 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0880 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    52 9 53 29 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0923 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 52 13 29 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3560
    ordered_query3497 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 9 13 4 1 38 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3603 ordered_query0616 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0833_0833 :
    rowColumnCheck integerGrams directData pair0833 833 = true :=
  row_decoded_column integerGrams directData pair0833 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair0833 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833
    pair0833 13 53 13 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0833.permutations pair_query0833.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0833 pair0833 833 833 25 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query0833 holo_map025 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 53 53 0 0 13 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0924 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 13 53 25 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0924 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 53 13 25 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3564 ordered_query3564
    mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 13 13 0 0 53 13 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3564 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0833_1040 :
    rowColumnCheck integerGrams directData pair0833 1040 = true :=
  row_decoded_column integerGrams directData pair0833 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1040 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0833 pair1040 13 53 17 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0833.permutations
    pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair1040 833 1040 25 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 54 53 66 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0888 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    54 17 53 91 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0925 ordered_query1192 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 17 54 13 91 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3568
    ordered_query3631 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 17 13 66 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3605 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0833_1363 :
    rowColumnCheck integerGrams directData pair0833 1363 = true :=
  row_decoded_column integerGrams directData pair0833 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1363 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0833 pair1363 13 53 24 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0833.permutations
    pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair1363 833 1363 25 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 55 53 98 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0895 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    55 24 53 123 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0926 ordered_query1661 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 24 55 13 123 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3575
    ordered_query3698 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 24 13 98 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3606 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0833_1637 :
    rowColumnCheck integerGrams directData pair0833 1637 = true :=
  row_decoded_column integerGrams directData pair0833 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1637 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0833 pair1637 13 53 31 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0833.permutations
    pair_query1637.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair1637 833 1637 25 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query1637 holo_map025 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 56 53 96 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0902 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 56 31 53 121 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0927 ordered_query2130 mixed_map121 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 31 56 13 121 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3582 ordered_query3765 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    56 31 13 96 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3607 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0833_1834 :
    rowColumnCheck integerGrams directData pair0833 1834 = true :=
  row_decoded_column integerGrams directData pair0833 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1834 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833 pair1834 13 53 37 58 0 0 0 0 0 pair_query0833.permutations pair_query1834.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0833 pair1834 833 1834 25 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query1834 holo_map025 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    37 58 53 73 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0908 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 58 37 53 80 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0929 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 58 13 80 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query3899
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 58 37 13 73 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3609 ordered_query2492 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0833_1862 :
    rowColumnCheck integerGrams directData pair0833 1862 = true :=
  row_decoded_column integerGrams directData pair0833 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833 pair1862 13 53 38 57 0 0 0 0 0 pair_query0833.permutations pair_query1862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0833 pair1862 833 1862 25 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query1862 holo_map025 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    38 57 53 65 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0909 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 57 38 53 88 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0928 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 57 13 88 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3589 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 38 13 65 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3608 ordered_query2559 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0833_1893 :
    rowColumnCheck integerGrams directData pair0833 1893 = true :=
  row_decoded_column integerGrams directData pair0833 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1893 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0833
    pair1893 13 53 39 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0833.permutations pair_query1893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0833 pair1893 833 1893 25 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0833 pair_query1893 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 39 60 53 193 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0910 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 39 53 216 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0931 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 60 13 216 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3590 ordered_query4033
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 60 39 13 193 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3611 ordered_query2626 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0833_1919 :
    rowColumnCheck integerGrams directData pair0833 1919 = true :=
  row_decoded_column integerGrams directData pair0833 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0833 pair1919 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0833 pair1919 13 53 40 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0833.permutations
    pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData pair0833 pair1919 833 1919 25 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0833
    pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 59 53 201 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0911 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    59 40 53 208 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0930 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 59 13 208 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3591 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    59 40 13 201 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3610 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0834_0834 :
    rowColumnCheck integerGrams directData pair0834 834 = true :=
  row_decoded_column integerGrams directData pair0834 pair0834 834 pair_query0834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0834 pair0834 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0834
    pair0834 13 54 13 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0834.permutations pair_query0834.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0834 pair0834 834 834 91 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0834 pair_query0834 holo_map091 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 54 54 0 0 13 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0925 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 54 13 54 91 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0925 ordered_query0925 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 13 54 13 91 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3631 ordered_query3631 mixed_map091
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 13 13 0 0 54 13 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3631 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0834_1039 :
    rowColumnCheck integerGrams directData pair0834 1039 = true :=
  row_decoded_column integerGrams directData pair0834 pair1039 1039 pair_query1039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0834 pair1039 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0834
    pair1039 13 54 17 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0834.permutations pair_query1039.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0834 pair1039 834 1039 91 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0834 pair_query1039 holo_map091
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 17 53 54 66 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0888 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 17 54 25 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0924 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 53 13 25 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3635 ordered_query3564 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 17 13 66 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3671 ordered_query1152 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0834_1269 :
    rowColumnCheck integerGrams directData pair0834 1269 = true :=
  row_decoded_column integerGrams directData pair0834 pair1269 1269 pair_query1269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0834 pair1269 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0834
    pair1269 13 54 22 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0834.permutations pair_query1269.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0834 pair1269 834 1269 91 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0834 pair_query1269 holo_map091
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 22 48 54 10 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0893 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 22 54 81 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0919 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 48 13 81 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3640 ordered_query3229 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 22 13 10 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1487 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0835_0835 :
    rowColumnCheck integerGrams directData pair0835 835 = true :=
  row_decoded_column integerGrams directData pair0835 pair0835 835 pair_query0835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0835 pair0835 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0835
    pair0835 13 55 13 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0835.permutations pair_query0835.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0835 pair0835 835 835 123 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0835 pair_query0835 holo_map123 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 55 55 0 0 13 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0926 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 55 13 55 123 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0926 ordered_query0926 mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 13 55 13 123 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3698 ordered_query3698 mixed_map123
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 13 13 0 0 55 13 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3698 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0835_1361 :
    rowColumnCheck integerGrams directData pair0835 1361 = true :=
  row_decoded_column integerGrams directData pair0835 pair1361 1361 pair_query1361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0835 pair1361 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0835
    pair1361 13 55 24 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0835.permutations pair_query1361.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0835 pair1361 835 1361 123 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0835 pair_query1361 holo_map123
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 24 53 55 98 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0895 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53 24 55 25 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0924 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 53 13 25 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3709 ordered_query3564 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 24 13 98 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3738 ordered_query1621 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0835_1556 :
    rowColumnCheck integerGrams directData pair0835 1556 = true :=
  row_decoded_column integerGrams directData pair0835 pair1556 1556 pair_query1556.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0835 pair1556 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0835
    pair1556 13 55 29 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0835.permutations pair_query1556.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0835 pair1556 835 1556 123 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0835 pair_query1556 holo_map123
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 29 48 55 42 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0900 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48 29 55 81 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0919 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 48 13 81 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3714 ordered_query3229 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 29 13 42 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1956 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0836_0836 :
    rowColumnCheck integerGrams directData pair0836 836 = true :=
  row_decoded_column integerGrams directData pair0836 pair0836 836 pair_query0836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0836 pair0836 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0836
    pair0836 13 56 13 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0836.permutations pair_query0836.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0836 pair0836 836 836 121 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0836 pair_query0836 holo_map121 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 56 56 0 0 13 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0884
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0927 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 56 13 56 121 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0927 ordered_query0927 mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 13 56 13 121 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3765 ordered_query3765 mixed_map121
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 13 13 0 0 56 13 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3765 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0836_1634 :
    rowColumnCheck integerGrams directData pair0836 1634 = true :=
  row_decoded_column integerGrams directData pair0836 pair1634 1634 pair_query1634.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0836 pair1634 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0836
    pair1634 13 56 31 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0836.permutations pair_query1634.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0836 pair1634 836 1634 121 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0836 pair_query1634 holo_map121
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 31 53 56 96 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0902 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 53
    31 56 25 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0924 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 53 13 25 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3783
    ordered_query3564 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 53 31 13 96 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3805 ordered_query2090 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0836_1794 :
    rowColumnCheck integerGrams directData pair0836 1794 = true :=
  row_decoded_column integerGrams directData pair0836 pair1794 1794 pair_query1794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0836 pair1794 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0836
    pair1794 13 56 36 48 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0836.permutations pair_query1794.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0836 pair1794 836 1794 121 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0836 pair_query1794 holo_map121
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 36 48 56 40 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0907 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 48
    36 56 81 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0919 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 48 13 81 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3788
    ordered_query3229 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48 36 13 40 2 15 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2425 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0837_0129 :
    rowColumnCheck integerGrams directData pair0837 129 = true :=
  row_decoded_column integerGrams directData pair0837 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0129 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837
    pair0129 13 57 1 63 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0837.permutations pair_query0129.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0837 pair0129 837 129 88 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0129 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 63 57 64 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0872 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 63 1 57 24 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0934 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 63 13 24 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3820
    ordered_query4234 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 1 13 64 1 9 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0837_0382 :
    rowColumnCheck integerGrams directData pair0837 382 = true :=
  row_decoded_column integerGrams directData pair0837 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair0382 13 57 5 62 0 0 0 0 0 pair_query0837.permutations pair_query0382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair0382 837 382 88 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0382 holo_map088 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5
    62 57 68 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 62 5 57 28 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0933 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 62 13 28 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query4167 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 5 13 68 1 9 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0348 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0837_0619 :
    rowColumnCheck integerGrams directData pair0837 619 = true :=
  row_decoded_column integerGrams directData pair0837 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0619 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair0619 13 57 9 61 0 0 0 0 0 pair_query0837.permutations pair_query0619.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair0619 837 619 88 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0619 holo_map088 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9
    61 57 4 1 31 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0880 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 61 9 57 92 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0932 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0110
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 61 13 92 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3828 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 9 13 4 1 9 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0837_0784 :
    rowColumnCheck integerGrams directData pair0837 784 = true :=
  row_decoded_column integerGrams directData pair0837 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0784 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837
    pair0784 13 57 12 58 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0837.permutations pair_query0784.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0837 pair0784 837 784 88 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0784 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 58 57 8 1 13 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0883 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 58 12 57 80 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0929 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 58 13 80 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3831
    ordered_query3899 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 12 13 8 1 9 3 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0363
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0837_0837 :
    rowColumnCheck integerGrams directData pair0837 837 = true :=
  row_decoded_column integerGrams directData pair0837 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0837 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0837 pair0837 13 57 13 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0837.permutations
    pair_query0837.permutations (row_hnum_of_cached_queries integerGrams directData pair0837 pair0837 837 837 88 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0837
    pair_query0837 holo_map088 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 57 57 0 0 13 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0884 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0928 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 13 57 13 57 88 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0928 ordered_query0928 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 13 57 13 88 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3832 ordered_query3832 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 13 13 0 0 57 13 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3832 (by decide +kernel) )) scalar036_03)

theorem coefficient_0837_0893 :
    rowColumnCheck integerGrams directData pair0837 893 = true :=
  row_decoded_column integerGrams directData pair0837 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0893 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair0893 13 57 14 60 0 0 0 0 0 pair_query0837.permutations pair_query0893.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair0893 837 893 88 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0893 holo_map088 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 14 60
    57 128 1 33 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0885 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 60 14 57 216 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0931 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 60 13 216 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3833 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 14 13 128 1 9 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0951
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0837_0944 :
    rowColumnCheck integerGrams directData pair0837 944 = true :=
  row_decoded_column integerGrams directData pair0837 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0837 pair0944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0837 pair0944 13 57 15 59 0 0 0 0 0 pair_query0837.permutations pair_query0944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0837 pair0944 837 944 88 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0837 pair_query0944 holo_map088 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 59
    57 136 1 23 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0939 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 59 15 57 208 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0930 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 59 13 208 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3834 ordered_query3966 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 15 13 136 1 9 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query1018
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0393 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
