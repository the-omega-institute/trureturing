/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch006.coefficient_0657_2115
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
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

theorem coefficient_0657_2115 :
    rowColumnCheck integerGrams directData pair0657 2115 = true :=
  row_decoded_column integerGrams directData pair0657 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair2115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0657 pair2115 10 42 49 57 0 0 0 0 0 pair_query0657.permutations pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0657 pair2115 657 2115 137 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0657 pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 57 42 85 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 49 42 220 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query3325 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 57 10 220 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2863 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 49 10 85 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2871 ordered_query3293
    mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0657_2133 :
    rowColumnCheck integerGrams directData pair0657 2133 = true :=
  row_decoded_column integerGrams directData pair0657 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0657 pair2133 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0657 pair2133 10 42 50 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0657.permutations
    pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData pair0657 pair2133 657 2133 137 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0657
    pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 58 42 93 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0720 ordered_query3928 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    58 50 42 212 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0728 ordered_query3392 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 58 10 212 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2864 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    58 50 10 93 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2872 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0658_0172 :
    rowColumnCheck integerGrams directData pair0658 172 = true :=
  row_decoded_column integerGrams directData pair0658 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658 pair0172 10 43 2 41 0 0 0 0 0 pair_query0658.permutations pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0658 pair0172 658 172 141 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 41
    43 68 1 12 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 2 43 201 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 41 10 201 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2883 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 2 10 68 1 37 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1482 (by decide +kernel) )) scalar065_10)

theorem coefficient_0658_0297 :
    rowColumnCheck integerGrams directData pair0658 297 = true :=
  row_decoded_column integerGrams directData pair0658 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658 pair0297 10 43 4 39 0 0 0 0 0 pair_query0658.permutations pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0658 pair0297 658 297 141 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 39
    43 200 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 39 4 43 69 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 39 10 69 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 4 10 200 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0278
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0658_0360 :
    rowColumnCheck integerGrams directData pair0658 360 = true :=
  row_decoded_column integerGrams directData pair0658 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0360 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0658 pair0360 10 43 5 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0658.permutations
    pair_query0360.permutations (row_hnum_of_cached_queries integerGrams directData pair0658 pair0360 658 360 141 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0658
    pair_query0360 holo_map141 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 40 43 192 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    40 5 43 77 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0710 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 5 40 10 77 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2886
    ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 5 10 192 2 14 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2921 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0658_0418 :
    rowColumnCheck integerGrams directData pair0658 418 = true :=
  row_decoded_column integerGrams directData pair0658 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658 pair0418 10 43 6 37 0 0 0 0 0 pair_query0658.permutations pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0658 pair0418 658 418 141 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 37
    43 64 1 22 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0887 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 37 6 43 205 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 37 10 205 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2887 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 6 10 64 1 17 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0658_0479 :
    rowColumnCheck integerGrams directData pair0658 479 = true :=
  row_decoded_column integerGrams directData pair0658 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0479 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658
    pair0479 10 43 7 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0658.permutations pair_query0479.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0658 pair0479 658 479 141 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0479 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 38 43 72 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 7 43 197 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0708 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 38 10 197 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2888 ordered_query2556
    mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 7 10 72 2 14 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419 (by decide +kernel) )) scalar056_06)

theorem coefficient_0658_0658 :
    rowColumnCheck integerGrams directData pair0658 658 = true :=
  row_decoded_column integerGrams directData pair0658 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0658 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658
    pair0658 10 43 10 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0658.permutations pair_query0658.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0658 pair0658 658 658 141 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0658 holo_map141 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 43 43 0 0 10 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 10 43 141 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0713 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 43 10 141 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2891 ordered_query2891
    mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 10 10 0 0 43 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2891 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0658_0875 :
    rowColumnCheck integerGrams directData pair0658 875 = true :=
  row_decoded_column integerGrams directData pair0658 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair0875 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658
    pair0875 10 43 14 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0658.permutations pair_query0875.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0658 pair0875 658 875 141 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0658 pair_query0875 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 42 43 4 1 22 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0907 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 14 43 137 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0712 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 42 10 137 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2895 ordered_query2824
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 14 10 4 1 37 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1512 (by decide +kernel) )) scalar036_01)

theorem coefficient_0658_2119 :
    rowColumnCheck integerGrams directData pair0658 2119 = true :=
  row_decoded_column integerGrams directData pair0658 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair2119 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0658
    pair2119 10 43 49 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0658.permutations pair_query2119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0658 pair2119 658 2119 141 3 5 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0658 pair_query2119 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 61 43 85 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0719 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 49 43 216 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0731 ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49 61 10 216 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2930 ordered_query4097
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 49 10 85 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0658_2150 :
    rowColumnCheck integerGrams directData pair0658 2150 = true :=
  row_decoded_column integerGrams directData pair0658 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0658 pair2150 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0658 pair2150 10 43 51 59 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0658.permutations
    pair_query2150.permutations (row_hnum_of_cached_queries integerGrams directData pair0658 pair2150 658 2150 141 3 5 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0658
    pair_query2150 holo_map141 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 59 43 217 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0721 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 51 43 84 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0729 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 59 10 84 2 27 12 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2932 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 59 51 10 217 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2940 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0659_0659 :
    rowColumnCheck integerGrams directData pair0659 659 = true :=
  row_decoded_column integerGrams directData pair0659 pair0659 659 pair_query0659.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0659 pair0659 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0659
    pair0659 10 44 10 44 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0659.permutations pair_query0659.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0659 pair0659 659 659 207 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0659 pair_query0659 holo_map207 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 44 44 0 0 10 44 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 44 10 44 207 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0714 ordered_query0714 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 10 44 10 207 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2958 ordered_query2958 mixed_map207
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 10 10 0 0 44 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2992 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2958 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0659_1077 :
    rowColumnCheck integerGrams directData pair0659 1077 = true :=
  row_decoded_column integerGrams directData pair0659 pair1077 1077 pair_query1077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0659 pair1077 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0659
    pair1077 10 44 18 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0659.permutations pair_query1077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0659 pair1077 659 1077 207 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0659 pair_query1077 holo_map207
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 42 44 70 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0688 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 18 44 137 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0712 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 42 10 137 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2966 ordered_query2824
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 18 10 70 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2990 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0659_1215 :
    rowColumnCheck integerGrams directData pair0659 1215 = true :=
  row_decoded_column integerGrams directData pair0659 pair1215 1215 pair_query1215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0659 pair1215 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0659
    pair1215 10 44 21 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0659.permutations pair_query1215.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0659 pair1215 659 1215 207 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0659 pair_query1215 holo_map207
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 39 44 138 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0691 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 21 44 69 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0709 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 39 10 69 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2969 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 39 21 10 138 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2987 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0660_0660 :
    rowColumnCheck integerGrams directData pair0660 660 = true :=
  row_decoded_column integerGrams directData pair0660 pair0660 660 pair_query0660.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0660 pair0660 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0660
    pair0660 10 45 10 45 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0660.permutations pair_query0660.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0660 pair0660 660 660 239 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0660 pair_query0660 holo_map239 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 45 45 0 0 10 45 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 45 10 45 239 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0715 ordered_query0715 mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 10 45 10 239 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3025 ordered_query3025 mixed_map239
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 10 10 0 0 45 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3060 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3025 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0660_1392 :
    rowColumnCheck integerGrams directData pair0660 1392 = true :=
  row_decoded_column integerGrams directData pair0660 pair1392 1392 pair_query1392.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0660 pair1392 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0660
    pair1392 10 45 25 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0660.permutations pair_query1392.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0660 pair1392 660 1392 239 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0660 pair_query1392 holo_map239
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 42 45 102 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0695 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 25 45 137 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0712 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 42 10 137 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3040 ordered_query2824
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 25 10 102 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3057 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0660_1509 :
    rowColumnCheck integerGrams directData pair0660 1509 = true :=
  row_decoded_column integerGrams directData pair0660 pair1509 1509 pair_query1509.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0660 pair1509 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0660
    pair1509 10 45 28 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0660.permutations pair_query1509.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0660 pair1509 660 1509 239 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0660 pair_query1509 holo_map239
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 39 45 170 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0698 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 28 45 69 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0709 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 39 10 69 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3043 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 28 10 170 2 14 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3054 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0661_0661 :
    rowColumnCheck integerGrams directData pair0661 661 = true :=
  row_decoded_column integerGrams directData pair0661 pair0661 661 pair_query0661.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0661 pair0661 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0661
    pair0661 10 46 10 46 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0661.permutations pair_query0661.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0661 pair0661 661 661 237 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0661 pair_query0661 holo_map237 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 46 46 0 0 10 46 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 46 10 46 237 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0716 ordered_query0716 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 10 46 10 237 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3092 ordered_query3092 mixed_map237
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 10 10 0 0 46 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3128 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3092 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0661_1658 :
    rowColumnCheck integerGrams directData pair0661 1658 = true :=
  row_decoded_column integerGrams directData pair0661 pair1658 1658 pair_query1658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0661 pair1658 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0661
    pair1658 10 46 32 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0661.permutations pair_query1658.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0661 pair1658 661 1658 237 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0661 pair_query1658 holo_map237
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 42 46 100 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0702 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42
    32 46 137 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0712 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 42 10 137 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3114
    ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 32 10 100 2 14 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3124 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0661_1754 :
    rowColumnCheck integerGrams directData pair0661 1754 = true :=
  row_decoded_column integerGrams directData pair0661 pair1754 1754 pair_query1754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0661 pair1754 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0661
    pair1754 10 46 35 39 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0661.permutations pair_query1754.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0661 pair1754 661 1754 237 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0661 pair_query1754 holo_map237
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 39 46 168 2 3 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0705 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39
    35 46 69 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0709 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 39 10 69 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3117
    ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 39 35 10 168 2 14 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3121 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0404 (by decide +kernel) )) scalar036_00)

theorem coefficient_0662_0183 :
    rowColumnCheck integerGrams directData pair0662 183 = true :=
  row_decoded_column integerGrams directData pair0662 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0183 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662
    pair0183 10 47 2 52 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0662.permutations pair_query0183.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0662 pair0183 662 183 221 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0183 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 52 47 68 1 12 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 2 47 153 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 2 52 10 153 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3151 ordered_query3494 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 2 10 68 1 8 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0322 (by decide +kernel) )) scalar036_02)

theorem coefficient_0662_0434 :
    rowColumnCheck integerGrams directData pair0662 434 = true :=
  row_decoded_column integerGrams directData pair0662 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0434 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair0434 10 47 6 53 0 0 0 0 0 pair_query0662.permutations pair_query0434.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair0434 662 434 221 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0434 holo_map221 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    53 47 64 1 22 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0898 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 53 6 47 157 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 53 10 157 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 6 10 64 1 8 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0352 (by decide +kernel) )) scalar065_10)

theorem coefficient_0662_0549 :
    rowColumnCheck integerGrams directData pair0662 549 = true :=
  row_decoded_column integerGrams directData pair0662 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0549 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662
    pair0549 10 47 8 49 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0662.permutations pair_query0549.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0662 pair0549 662 549 221 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0549 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 49 47 136 1 12 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 8 47 85 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 8 49 10 85 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3293 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 8 10 136 1 8 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0322 (by decide +kernel) )) scalar036_02)

theorem coefficient_0662_0608 :
    rowColumnCheck integerGrams directData pair0662 608 = true :=
  row_decoded_column integerGrams directData pair0662 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0608 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair0608 10 47 9 50 0 0 0 0 0 pair_query0662.permutations pair_query0608.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair0608 662 608 221 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0608 holo_map221 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    50 47 128 1 22 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0898 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 50 9 47 93 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0720 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 50 10 93 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 9 10 128 1 8 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0352 (by decide +kernel) )) scalar065_10)

theorem coefficient_0662_0662 :
    rowColumnCheck integerGrams directData pair0662 662 = true :=
  row_decoded_column integerGrams directData pair0662 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0662 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0662 pair0662 10 47 10 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0662.permutations
    pair_query0662.permutations (row_hnum_of_cached_queries integerGrams directData pair0662 pair0662 662 662 221 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0662
    pair_query0662 holo_map221 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 47 47 0 0 10 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0717 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 47 10 47 221 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0717 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 47 10 221 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3159 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 10 10 0 0 47 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3159 (by decide +kernel) )) scalar036_03)

theorem coefficient_0662_0719 :
    rowColumnCheck integerGrams directData pair0662 719 = true :=
  row_decoded_column integerGrams directData pair0662 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair0719 10 47 11 48 0 0 0 0 0 pair_query0662.permutations pair_query0719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair0719 662 719 221 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0719 holo_map221 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 48 47 8 1 22 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0898 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 48 11 47 213 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0718 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 48 10 213 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 11 10 8 1 8 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0352 (by decide +kernel) )) scalar065_10)

theorem coefficient_0662_0884 :
    rowColumnCheck integerGrams directData pair0662 884 = true :=
  row_decoded_column integerGrams directData pair0662 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair0884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair0884 10 47 14 51 0 0 0 0 0 pair_query0662.permutations pair_query0884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair0884 662 884 221 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query0884 holo_map221 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 51 47 4 1 22 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0898 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 14 47 217 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 51 10 217 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 14 10 4 1 8 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0352 (by decide +kernel) )) scalar065_10)

theorem coefficient_0662_1895 :
    rowColumnCheck integerGrams directData pair0662 1895 = true :=
  row_decoded_column integerGrams directData pair0662 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair1895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair1895 10 47 39 62 0 0 0 0 0 pair_query0662.permutations pair_query1895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair1895 662 1895 221 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query1895 holo_map221 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    39 62 47 69 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 39 47 152 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 62 10 152 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 39 10 69 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0662_1970 :
    rowColumnCheck integerGrams directData pair0662 1970 = true :=
  row_decoded_column integerGrams directData pair0662 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0662 pair1970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0662 pair1970 10 47 42 59 0 0 0 0 0 pair_query0662.permutations pair_query1970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0662 pair1970 662 1970 221 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0662 pair_query1970 holo_map221 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 59 47 137 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 42 47 84 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 59 10 84 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 42 10 137 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3208 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0663_0247 :
    rowColumnCheck integerGrams directData pair0663 247 = true :=
  row_decoded_column integerGrams directData pair0663 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663 pair0247 10 48 3 52 0 0 0 0 0 pair_query0663.permutations pair_query0247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0663 pair0247 663 247 213 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0247 holo_map213 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    52 48 76 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 52 3 48 153 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0249 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 52 10 153 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 3 10 76 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0663_0494 :
    rowColumnCheck integerGrams directData pair0663 494 = true :=
  row_decoded_column integerGrams directData pair0663 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0494 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663
    pair0494 10 48 7 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0663.permutations pair_query0494.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0663 pair0494 663 494 213 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0494
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 53 48 72 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    53 7 48 157 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0723 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 53 10 157 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3223
    ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 7 10 72 2 6 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0663_0550 :
    rowColumnCheck integerGrams directData pair0663 550 = true :=
  row_decoded_column integerGrams directData pair0663 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0550 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663 pair0550 10 48 8 50 0 0 0 0 0 pair_query0663.permutations pair_query0550.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0663 pair0550 663 550 213 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0550 holo_map213 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    50 48 136 1 12 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 50 8 48 93 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0720 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8 50 10 93 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3224 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 8 10 136 1 28 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1122 (by decide +kernel) )) scalar065_10)

theorem coefficient_0663_0607 :
    rowColumnCheck integerGrams directData pair0663 607 = true :=
  row_decoded_column integerGrams directData pair0663 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0607 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663
    pair0607 10 48 9 49 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0663.permutations pair_query0607.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0663 pair0607 663 607 213 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0607
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 49 48 128 1 22 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 9 48 85 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 49 10 85 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3225
    ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 9 10 128 1 38 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0663_0663 :
    rowColumnCheck integerGrams directData pair0663 663 = true :=
  row_decoded_column integerGrams directData pair0663 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0663 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663
    pair0663 10 48 10 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0663.permutations pair_query0663.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0663 pair0663 663 663 213 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0663 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 48 48 0 0 10 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48
    10 48 213 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0718 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 48 10 213 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3226
    ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 10 10 0 0 48 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3226 (by decide +kernel) )) scalar056_13)

theorem coefficient_0663_0718 :
    rowColumnCheck integerGrams directData pair0663 718 = true :=
  row_decoded_column integerGrams directData pair0663 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663 pair0718 10 48 11 47 0 0 0 0 0 pair_query0663.permutations pair_query0718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0663 pair0718 663 718 213 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0663 pair_query0718 holo_map213 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 47 48 8 1 22 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 47 11 48 221 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 47 10 221 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3227 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 11 10 8 1 18 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0663_0936 :
    rowColumnCheck integerGrams directData pair0663 936 = true :=
  row_decoded_column integerGrams directData pair0663 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair0936 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0663 pair0936 10 48 15 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0663.permutations
    pair_query0936.permutations (row_hnum_of_cached_queries integerGrams directData pair0663 pair0936 663 936 213 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0663
    pair_query0936 holo_map213 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 51 48 12 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    51 15 48 217 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0721 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 51 10 217 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3231 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    51 15 10 12 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3267 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0195 (by decide +kernel) )) scalar056_02)

theorem coefficient_0663_1922 :
    rowColumnCheck integerGrams directData pair0663 1922 = true :=
  row_decoded_column integerGrams directData pair0663 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair1922 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0663 pair1922 10 48 40 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0663.permutations
    pair_query1922.permutations (row_hnum_of_cached_queries integerGrams directData pair0663 pair1922 663 1922 213 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0663
    pair_query1922 holo_map213 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 62 48 77 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0710 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    62 40 48 152 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0732 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 40 62 10 152 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3256 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 62 40 10 77 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3278 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0663_1971 :
    rowColumnCheck integerGrams directData pair0663 1971 = true :=
  row_decoded_column integerGrams directData pair0663 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0663 pair1971 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0663
    pair1971 10 48 42 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0663.permutations pair_query1971.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0663 pair1971 663 1971 213 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0663 pair_query1971
    holo_map213 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 60 48 137 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 42 48 92 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0730 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 60 10 92 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3258
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 60 42 10 137 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3276 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0664_0052 :
    rowColumnCheck integerGrams directData pair0664 52 = true :=
  row_decoded_column integerGrams directData pair0664 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0052 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0664 pair0052 10 49 0 52 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0664.permutations
    pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair0052 664 52 85 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 52 49 204 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    52 0 49 153 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0722 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 52 10 153 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3283
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 0 10 204 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3335 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0664_0311 :
    rowColumnCheck integerGrams directData pair0664 311 = true :=
  row_decoded_column integerGrams directData pair0664 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664 pair0311 10 49 4 53 0 0 0 0 0 pair_query0664.permutations pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0664 pair0311 664 311 85 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4
    53 49 200 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 53 4 49 157 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 4 53 10 157 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 4 10 200 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0664_0547 :
    rowColumnCheck integerGrams directData pair0664 547 = true :=
  row_decoded_column integerGrams directData pair0664 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0547 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0664 pair0547 10 49 8 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0664.permutations
    pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair0547 664 547 85 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 47 49 136 1 12 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    47 8 49 221 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0717 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 8 47 10 221 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3291
    ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 8 10 136 1 18 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0722
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0664_0606 :
    rowColumnCheck integerGrams directData pair0664 606 = true :=
  row_decoded_column integerGrams directData pair0664 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0606 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0664 pair0606 10 49 9 48 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0664.permutations
    pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair0606 664 606 85 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 48 49 128 1 22 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 48 9 49 213 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0718 ordered_query0652 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 48 10 213 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3292 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 48 9 10 128 1 28 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3331 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152 (by decide +kernel) )) scalar063_00)

theorem coefficient_0664_0664 :
    rowColumnCheck integerGrams directData pair0664 664 = true :=
  row_decoded_column integerGrams directData pair0664 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0664 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664
    pair0664 10 49 10 49 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0664.permutations pair_query0664.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0664 pair0664 664 664 85 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query0664 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 49 49 0 0 10 49 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 10 49 85 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 49 10 85 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3293
    mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 10 10 0 0 49 10 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3293 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0664_0721 :
    rowColumnCheck integerGrams directData pair0664 721 = true :=
  row_decoded_column integerGrams directData pair0664 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0721 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0664 pair0721 10 49 11 50 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0664.permutations
    pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair0721 664 721 85 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 50 49 8 1 22 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    50 11 49 93 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0720 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 50 10 93 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3294
    ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 11 10 8 1 28 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3333 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0664_0777 :
    rowColumnCheck integerGrams directData pair0664 777 = true :=
  row_decoded_column integerGrams directData pair0664 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair0777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664 pair0777 10 49 12 51 0 0 0 0 0 pair_query0664.permutations pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0664 pair0777 664 777 85 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 51 49 140 2 21 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 12 49 217 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 51 10 217 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 12 10 140 2 6 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0664_1230 :
    rowColumnCheck integerGrams directData pair0664 1230 = true :=
  row_decoded_column integerGrams directData pair0664 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1230 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0664 pair1230 10 49 21 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0664.permutations
    pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair1230 664 1230 85 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 54 49 138 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    54 21 49 223 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0724 ordered_query1456 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 21 54 10 223 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3304
    ordered_query3628 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 21 10 138 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3337 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0664_1525 :
    rowColumnCheck integerGrams directData pair0664 1525 = true :=
  row_decoded_column integerGrams directData pair0664 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1525 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0664 pair1525 10 49 28 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0664.permutations
    pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair1525 664 1525 85 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 55 49 170 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0698 ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    55 28 49 255 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0725 ordered_query1925 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 28 55 10 255 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3311
    ordered_query3695 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55 28 10 170 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3338 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0664_1771 :
    rowColumnCheck integerGrams directData pair0664 1771 = true :=
  row_decoded_column integerGrams directData pair0664 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1771 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0664 pair1771 10 49 35 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0664.permutations
    pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair1771 664 1771 85 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 56 49 168 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0705 ordered_query3801 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 56 35 49 253 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0726 ordered_query2394 mixed_map253 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 35 56 10 253 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3318 ordered_query3762 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    56 35 10 168 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3339 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0664_1838 :
    rowColumnCheck integerGrams directData pair0664 1838 = true :=
  row_decoded_column integerGrams directData pair0664 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664 pair1838 10 49 37 62 0 0 0 0 0 pair_query0664.permutations pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0664 pair1838 664 1838 85 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    37 62 49 205 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 37 49 152 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query2528 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 62 10 152 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3320 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 37 10 205 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3345 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0664_1949 :
    rowColumnCheck integerGrams directData pair0664 1949 = true :=
  row_decoded_column integerGrams directData pair0664 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1949 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0664 pair1949 10 49 41 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0664.permutations
    pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData pair0664 pair1949 664 1949 85 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0664
    pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 63 49 201 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0711 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 41 49 156 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0733 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 63 10 156 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3324
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 41 10 201 3 14 13 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3346 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0664_1968 :
    rowColumnCheck integerGrams directData pair0664 1968 = true :=
  row_decoded_column integerGrams directData pair0664 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664 pair1968 10 49 42 57 0 0 0 0 0 pair_query0664.permutations pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0664 pair1968 664 1968 85 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 57 49 137 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 42 49 220 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 57 10 220 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3325 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 42 10 137 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3340 ordered_query2824 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0664_1996 :
    rowColumnCheck integerGrams directData pair0664 1996 = true :=
  row_decoded_column integerGrams directData pair0664 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0664 pair1996 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0664
    pair1996 10 49 43 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0664.permutations pair_query1996.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0664 pair1996 664 1996 85 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0664 pair_query1996 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 61 49 141 3 5 17 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0713
    ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 43 49 216 3 5 17 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0731 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 61 10 216 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3326 ordered_query4097
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 61 43 10 141 3 14 13 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3344 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0665_0118 :
    rowColumnCheck integerGrams directData pair0665 118 = true :=
  row_decoded_column integerGrams directData pair0665 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665 pair0118 10 50 1 52 0 0 0 0 0 pair_query0665.permutations pair_query0118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0665 pair0118 665 118 93 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0118 holo_map093 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 52
    50 196 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 52 1 50 153 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 52 10 153 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 1 10 196 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0665_0373 :
    rowColumnCheck integerGrams directData pair0665 373 = true :=
  row_decoded_column integerGrams directData pair0665 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0373 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0665 pair0373 10 50 5 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0665.permutations
    pair_query0373.permutations (row_hnum_of_cached_queries integerGrams directData pair0665 pair0373 665 373 93 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0665
    pair_query0373 holo_map093 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 53 50 192 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    53 5 50 157 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0723 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 53 10 157 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3355
    ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 5 10 192 2 6 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3403 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0665_0548 :
    rowColumnCheck integerGrams directData pair0665 548 = true :=
  row_decoded_column integerGrams directData pair0665 pair0548 548 pair_query0548.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0548 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665 pair0548 10 50 8 48 0 0 0 0 0 pair_query0665.permutations pair_query0548.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0665 pair0548 665 548 93 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0548 holo_map093 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 48
    50 136 1 12 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 48 8 50 213 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0718 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 8 48 10 213 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3358 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 8 10 136 1 38 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

theorem coefficient_0665_0605 :
    rowColumnCheck integerGrams directData pair0665 605 = true :=
  row_decoded_column integerGrams directData pair0665 pair0605 605 pair_query0605.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0605 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665 pair0605 10 50 9 47 0 0 0 0 0 pair_query0665.permutations pair_query0605.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0665 pair0605 665 605 93 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0605 holo_map093 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 47
    50 128 1 22 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 47 9 50 221 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 47 10 221 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3359 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 9 10 128 1 18 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0665_0665 :
    rowColumnCheck integerGrams directData pair0665 665 = true :=
  row_decoded_column integerGrams directData pair0665 pair0665 665 pair_query0665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0665 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665
    pair0665 10 50 10 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0665.permutations pair_query0665.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0665 pair0665 665 665 93 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0665 holo_map093 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 50 50 0 0 10 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0720 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 10 50 93 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0720 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 50 10 93 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3360 ordered_query3360
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 10 10 0 0 50 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3360 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0665_0720 :
    rowColumnCheck integerGrams directData pair0665 720 = true :=
  row_decoded_column integerGrams directData pair0665 pair0720 720 pair_query0720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0720 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665
    pair0720 10 50 11 49 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0665.permutations pair_query0720.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0665 pair0720 665 720 93 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0720 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 49 50 8 1 22 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 11 50 85 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 49 10 85 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3293 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 11 10 8 1 38 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552 (by decide +kernel) )) scalar036_01)

theorem coefficient_0665_0831 :
    rowColumnCheck integerGrams directData pair0665 831 = true :=
  row_decoded_column integerGrams directData pair0665 pair0831 831 pair_query0831.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair0831 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665
    pair0831 10 50 13 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0665.permutations pair_query0831.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0665 pair0831 665 831 93 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0665 pair_query0831 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 51 50 132 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 13 50 217 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0721 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 51 10 217 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3363 ordered_query3427
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 13 10 132 2 6 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) )) scalar056_06)

theorem coefficient_0665_1867 :
    rowColumnCheck integerGrams directData pair0665 1867 = true :=
  row_decoded_column integerGrams directData pair0665 pair1867 1867 pair_query1867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair1867 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0665
    pair1867 10 50 38 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0665.permutations pair_query1867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0665 pair1867 665 1867 93 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0665 pair_query1867 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 62 50 197 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0708 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 38 50 152 2 3 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0732 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 62 10 152 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3388
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 38 10 197 3 14 10
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3412 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0665_1969 :
    rowColumnCheck integerGrams directData pair0665 1969 = true :=
  row_decoded_column integerGrams directData pair0665 pair1969 1969 pair_query1969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0665 pair1969 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0665 pair1969 10 50 42 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0665.permutations
    pair_query1969.permutations (row_hnum_of_cached_queries integerGrams directData pair0665 pair1969 665 1969 93 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0665
    pair_query1969 holo_map093 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 58 50 137 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    58 42 50 212 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0728 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 58 10 212 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3392 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    58 42 10 137 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3408 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0656 (by decide +kernel) )) scalar056_02)

theorem coefficient_0666_0184 :
    rowColumnCheck integerGrams directData pair0666 184 = true :=
  row_decoded_column integerGrams directData pair0666 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666 pair0184 10 51 2 53 0 0 0 0 0 pair_query0666.permutations pair_query0184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0666 pair0184 666 184 217 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0184 holo_map217 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    53 51 68 1 12 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 53 2 51 157 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 53 10 157 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 2 10 68 1 28 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1122 (by decide +kernel) )) scalar065_10)

theorem coefficient_0666_0433 :
    rowColumnCheck integerGrams directData pair0666 433 = true :=
  row_decoded_column integerGrams directData pair0666 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0433 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666
    pair0433 10 51 6 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0666.permutations pair_query0433.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0666 pair0433 666 433 217 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0433
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 52 51 64 1 22 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    52 6 51 153 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 52 10 153 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3423
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 6 10 64 1 38 32 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0666_0666 :
    rowColumnCheck integerGrams directData pair0666 666 = true :=
  row_decoded_column integerGrams directData pair0666 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0666 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666
    pair0666 10 51 10 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0666.permutations pair_query0666.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0666 pair0666 666 666 217 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0666 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 51 51 0 0 10 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51
    10 51 217 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0721 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 51 10 217 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3427
    ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 10 10 0 0 51 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3427 (by decide +kernel) )) scalar056_13)

theorem coefficient_0666_0775 :
    rowColumnCheck integerGrams directData pair0666 775 = true :=
  row_decoded_column integerGrams directData pair0666 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0775 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666 pair0775 10 51 12 49 0 0 0 0 0 pair_query0666.permutations pair_query0775.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0666 pair0775 666 775 217 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0775 holo_map217 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 49 51 140 2 21 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 49 12 51 85 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 49 10 85 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 12 10 140 2 15 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0666_0830 :
    rowColumnCheck integerGrams directData pair0666 830 = true :=
  row_decoded_column integerGrams directData pair0666 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0830 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666
    pair0830 10 51 13 50 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0666.permutations pair_query0830.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0666 pair0830 666 830 217 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0830
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 50 51 132 2 22 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    50 13 51 93 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0720 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 50 10 93 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3430
    ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 13 10 132 2 15 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0666_0880 :
    rowColumnCheck integerGrams directData pair0666 880 = true :=
  row_decoded_column integerGrams directData pair0666 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666 pair0880 10 51 14 47 0 0 0 0 0 pair_query0666.permutations pair_query0880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0666 pair0880 666 880 217 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0666 pair_query0880 holo_map217 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 47 51 4 1 22 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 47 14 51 221 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 47 10 221 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3431 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 14 10 4 1 18 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0666_0933 :
    rowColumnCheck integerGrams directData pair0666 933 = true :=
  row_decoded_column integerGrams directData pair0666 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair0933 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0666 pair0933 10 51 15 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0666.permutations
    pair_query0933.permutations (row_hnum_of_cached_queries integerGrams directData pair0666 pair0933 666 933 217 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0666
    pair_query0933 holo_map217 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 48 51 12 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    48 15 51 213 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0718 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 48 10 213 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3432 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    48 15 10 12 2 15 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3465 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0447 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
