/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch001.coefficient_2127_1902
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2127_1902 :
    rowColumnCheck integerGrams directData pair2127 1902 = true :=
  row_decoded_column integerGrams directData pair2127 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2127 pair1902 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2127 pair1902 50 52 40 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2127.permutations
    pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData pair2127 pair1902 2127 1902 196 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2127
    pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 42 52 16 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3390 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 42 40 52 212 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3392 ordered_query2732 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 42 50 212 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3524 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 40 50 16 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query2730
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_2127_2127 :
    rowColumnCheck integerGrams directData pair2127 2127 = true :=
  row_decoded_column integerGrams directData pair2127 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2127 pair2127 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2127
    pair2127 50 52 50 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2127.permutations pair_query2127.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2127 pair2127 2127 2127 196 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2127 pair_query2127 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 52 52 0 0 50 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3400 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52
    50 52 196 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3402 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 52 50 196 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3534
    ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 50 50 0 0 52 50 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3534 (by decide +kernel) )) scalar063_06)

theorem coefficient_2127_2252 :
    rowColumnCheck integerGrams directData pair2127 2252 = true :=
  row_decoded_column integerGrams directData pair2127 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2127 pair2252 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2127 pair2252 50 52 60 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2127.permutations
    pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData pair2127 pair2252 2127 2252 196 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2127
    pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 62 52 1 1 23 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 62 60 52 197 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3412 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 62 50 197 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3544 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 60 50 1 1 25 33 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3546 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_2128_0015 :
    rowColumnCheck integerGrams directData pair2128 15 = true :=
  row_decoded_column integerGrams directData pair2128 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0015 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2128 pair0015 50 53 0 15 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2128.permutations
    pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair0015 2128 15 192 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 15 53 145 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3350 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    15 0 53 81 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3365 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 15 50 81 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 0 50 145 2 13 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3566 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0364
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2128_0080 :
    rowColumnCheck integerGrams directData pair2128 80 = true :=
  row_decoded_column integerGrams directData pair2128 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128 pair0080 50 53 1 14 0 0 0 0 0 pair_query2128.permutations pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2128 pair0080 2128 80 192 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    1 14 53 153 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 14 1 53 89 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 14 50 89 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 1 50 153 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3565 ordered_query0117 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_2128_0144 :
    rowColumnCheck integerGrams directData pair2128 144 = true :=
  row_decoded_column integerGrams directData pair2128 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128 pair0144 50 53 2 13 0 0 0 0 0 pair_query2128.permutations pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2128 pair0144 2128 144 192 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    2 13 53 25 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 13 2 53 217 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3363 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 13 50 217 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 2 50 25 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3564 ordered_query0184 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_2128_0207 :
    rowColumnCheck integerGrams directData pair2128 207 = true :=
  row_decoded_column integerGrams directData pair2128 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0207 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2128 pair0207 50 53 3 12 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2128.permutations
    pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair0207 2128 207 192 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 12 53 17 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3353 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 12 3 53 209 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3362 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 12 50 209 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3554 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    12 3 50 17 1 16 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3563 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0643 (by decide +kernel) )) scalar063_03)

theorem coefficient_2128_0269 :
    rowColumnCheck integerGrams directData pair2128 269 = true :=
  row_decoded_column integerGrams directData pair2128 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128 pair0269 50 53 4 11 0 0 0 0 0 pair_query2128.permutations pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2128 pair0269 2128 269 192 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 4 11 53 149 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3354 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 11 4 53 85 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3361 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 11 50 85 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 4 50 149 3 13 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query0318 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2128_0330 :
    rowColumnCheck integerGrams directData pair2128 330 = true :=
  row_decoded_column integerGrams directData pair2128 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0330 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2128 pair0330 50 53 5 10 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2128.permutations
    pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair0330 2128 330 192 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 10 53 157 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3355 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    10 5 53 93 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3360 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 10 50 93 3 13 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3556
    ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 5 50 157 3 13 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3561 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237
    (by decide +kernel) )) scalar063_02)

theorem coefficient_2128_0390 :
    rowColumnCheck integerGrams directData pair2128 390 = true :=
  row_decoded_column integerGrams directData pair2128 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0390 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128
    pair0390 50 53 6 9 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2128.permutations pair_query0390.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2128 pair0390 2128 390 192 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query0390 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 9 53 29 3 10 5 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3356 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 6 53 221 3 10 5 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3359 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 9 50 221 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3557 ordered_query0653
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 6 50 29 3 13 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3560 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) )) scalar063_01)

theorem coefficient_2128_0449 :
    rowColumnCheck integerGrams directData pair2128 449 = true :=
  row_decoded_column integerGrams directData pair2128 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair0449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128 pair0449 50 53 7 8 0 0 0 0 0 pair_query2128.permutations pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2128 pair0449 2128 449 192 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 7 8 53 21 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3357 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 8 7 53 213 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3358 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 8 50 213 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 7 50 21 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query0519 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )) scalar065_10)

theorem coefficient_2128_1105 :
    rowColumnCheck integerGrams directData pair2128 1105 = true :=
  row_decoded_column integerGrams directData pair2128 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair1105 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2128 pair1105 50 53 19 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2128.permutations
    pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair1105 2128 1105 192 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 19 22 53 19 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3369 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 22 19 53 211 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3372 ordered_query1326 mixed_map211 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 19 22 50 211 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3570 ordered_query1524 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    22 19 50 19 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3573 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_2128_1420 :
    rowColumnCheck integerGrams directData pair2128 1420 = true :=
  row_decoded_column integerGrams directData pair2128 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair1420 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2128 pair1420 50 53 26 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2128.permutations
    pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair1420 2128 1420 192 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 26 29 53 51 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3376 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 29 26 53 243 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3379 ordered_query1795 mixed_map243 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 26 29 50 243 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3577 ordered_query1993 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    29 26 50 51 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3580 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_2128_1686 :
    rowColumnCheck integerGrams directData pair2128 1686 = true :=
  row_decoded_column integerGrams directData pair2128 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair1686 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2128 pair1686 50 53 33 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2128.permutations
    pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair1686 2128 1686 192 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 33 36 53 49 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3383 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 36 33 53 241 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3386 ordered_query2264 mixed_map241 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 33 36 50 241 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3584 ordered_query2462 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    36 33 50 49 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3587 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_2128_1903 :
    rowColumnCheck integerGrams directData pair2128 1903 = true :=
  row_decoded_column integerGrams directData pair2128 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair1903 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2128 pair1903 50 53 40 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2128.permutations
    pair_query1903.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair1903 2128 1903 192 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query1903 holo_map192 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 43 53 16 1 23 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3390 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 43 40 53 208 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3393 ordered_query2733 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 43 50 208 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3591 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 40 50 16 1 26 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3594 ordered_query2730
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_2128_2128 :
    rowColumnCheck integerGrams directData pair2128 2128 = true :=
  row_decoded_column integerGrams directData pair2128 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair2128 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2128
    pair2128 50 53 50 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2128.permutations pair_query2128.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2128 pair2128 2128 2128 192 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2128 pair_query2128 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 53 53 0 0 50 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3400 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53
    50 53 192 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3403 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 53 50 192 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3601
    ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 50 50 0 0 53 50 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3601 (by decide +kernel) )) scalar063_06)

theorem coefficient_2128_2253 :
    rowColumnCheck integerGrams directData pair2128 2253 = true :=
  row_decoded_column integerGrams directData pair2128 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2128 pair2253 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2128 pair2253 50 53 60 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2128.permutations
    pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData pair2128 pair2253 2128 2253 192 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2128
    pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 63 53 1 1 23 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 63 60 53 193 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3413 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 60 63 50 193 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3611 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 60 50 1 1 26 33 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3614 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_2129_0019 :
    rowColumnCheck integerGrams directData pair2129 19 = true :=
  row_decoded_column integerGrams directData pair2129 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0019 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2129 pair0019 50 54 0 19 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2129.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair0019 2129 19 130 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 19 54 145 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3350 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    19 0 54 19 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3369 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 19 50 19 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 19 0 50 145 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3637 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2129_0084 :
    rowColumnCheck integerGrams directData pair2129 84 = true :=
  row_decoded_column integerGrams directData pair2129 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129 pair0084 50 54 1 18 0 0 0 0 0 pair_query2129.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2129 pair0084 2129 84 130 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    1 18 54 153 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 18 1 54 27 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3368 ordered_query0121 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 1 18 50 27 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3619 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 1 50 153 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3636 ordered_query0117 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2129_0148 :
    rowColumnCheck integerGrams directData pair2129 148 = true :=
  row_decoded_column integerGrams directData pair2129 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129 pair0148 50 54 2 17 0 0 0 0 0 pair_query2129.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2129 pair0148 2129 148 130 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    2 17 54 25 2 19 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 17 2 54 155 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3367 ordered_query0188 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 2 17 50 155 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3620 ordered_query1189 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 2 50 25 2 14 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3635 ordered_query0184 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_2129_0211 :
    rowColumnCheck integerGrams directData pair2129 211 = true :=
  row_decoded_column integerGrams directData pair2129 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0211 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2129 pair0211 50 54 3 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2129.permutations
    pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair0211 2129 211 130 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 16 54 17 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3353 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 16 3 54 147 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3366 ordered_query0255 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 3 16 50 147 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3621 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    16 3 50 17 1 17 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3634 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0683 (by decide +kernel) )) scalar063_03)

theorem coefficient_2129_0461 :
    rowColumnCheck integerGrams directData pair2129 461 = true :=
  row_decoded_column integerGrams directData pair2129 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0461 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2129 pair0461 50 54 7 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2129.permutations
    pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair0461 2129 461 130 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 20 54 21 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3357 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    20 7 54 151 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3370 ordered_query0523 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 7 20 50 151 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3625
    ordered_query1390 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 7 50 21 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3638 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2129_0692 :
    rowColumnCheck integerGrams directData pair2129 692 = true :=
  row_decoded_column integerGrams directData pair2129 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0692 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2129 pair0692 50 54 11 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2129.permutations
    pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair0692 2129 692 130 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 21 54 85 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3361 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    21 11 54 215 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3371 ordered_query0791 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 11 21 50 215 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3629
    ordered_query1457 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 11 50 85 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3639 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2129_0907 :
    rowColumnCheck integerGrams directData pair2129 907 = true :=
  row_decoded_column integerGrams directData pair2129 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair0907 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2129 pair0907 50 54 15 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2129.permutations
    pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair0907 2129 907 130 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 22 54 81 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3365 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    22 15 54 211 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3372 ordered_query1059 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 15 22 50 211 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3633
    ordered_query1524 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 15 50 81 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3640 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2129_1298 :
    rowColumnCheck integerGrams directData pair2129 1298 = true :=
  row_decoded_column integerGrams directData pair2129 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129 pair1298 50 54 23 33 0 0 0 0 0 pair_query2129.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2129 pair1298 2129 1298 130 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    23 33 54 179 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3373 ordered_query2265 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 33 23 54 49 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3383 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 33 50 49 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2261
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 33 23 50 179 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3651 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2129_1340 :
    rowColumnCheck integerGrams directData pair2129 1340 = true :=
  row_decoded_column integerGrams directData pair2129 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1340 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2129 pair1340 50 54 24 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2129.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair1340 2129 1340 130 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 24 32 54 187 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3374 ordered_query2198 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 32 24 54 57 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3382 ordered_query1662
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 24 32 50 57 3 13 3 18 (-1) 1
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3642 ordered_query2194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 32 24 50 187 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query3650 ordered_query1658 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2129_1381 :
    rowColumnCheck integerGrams directData pair2129 1381 = true :=
  row_decoded_column integerGrams directData pair2129 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1381 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129
    pair1381 50 54 25 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2129.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2129 pair1381 2129 1381 130 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 25 31 54 59 3 10 6 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3375 ordered_query2131 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 31 25 54 185 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3381 ordered_query1729 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 25 31 50 185 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3643
    ordered_query2127 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 31 25 50 59 3 12 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3649 ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2129_1421 :
    rowColumnCheck integerGrams directData pair2129 1421 = true :=
  row_decoded_column integerGrams directData pair2129 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129 pair1421 50 54 26 30 0 0 0 0 0 pair_query2129.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2129 pair1421 2129 1421 130 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    26 30 54 51 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3376 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 30 26 54 177 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3380 ordered_query1796 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 26 30 50 177 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3644 ordered_query2060
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 26 50 51 2 18 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )) scalar065_10)

theorem coefficient_2129_1904 :
    rowColumnCheck integerGrams directData pair2129 1904 = true :=
  row_decoded_column integerGrams directData pair2129 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1904 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2129 pair1904 50 54 40 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2129.permutations
    pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair1904 2129 1904 130 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 44 54 16 1 23 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3390 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 44 40 54 146 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3394 ordered_query2734
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 40 44 50 146 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3658 ordered_query2998 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 40 50 16 1 27 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1113 (by decide +kernel) )) scalar063_00)

theorem coefficient_2129_2129 :
    rowColumnCheck integerGrams directData pair2129 2129 = true :=
  row_decoded_column integerGrams directData pair2129 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair2129 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2129
    pair2129 50 54 50 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2129.permutations pair_query2129.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2129 pair2129 2129 2129 130 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2129 pair_query2129 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 54 54 0 0 50 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3400 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54
    50 54 130 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3404 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 54 50 130 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3668
    ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 50 50 0 0 54 50 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3668 (by decide +kernel) )) scalar063_06)

theorem coefficient_2129_2254 :
    rowColumnCheck integerGrams directData pair2129 2254 = true :=
  row_decoded_column integerGrams directData pair2129 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair2254 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2129 pair2254 50 54 60 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2129.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair2129 pair2254 2129 2254 130 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2129
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 64 54 1 1 23 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 64 60 54 131 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3414 ordered_query4074 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 60 64 50 131 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3678 ordered_query4338 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    64 60 50 1 1 27 33 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3682 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1113 (by decide +kernel) )) scalar063_00)

theorem coefficient_2130_0026 :
    rowColumnCheck integerGrams directData pair2130 26 = true :=
  row_decoded_column integerGrams directData pair2130 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0026 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2130 pair0026 50 55 0 26 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2130.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair0026 2130 26 162 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 26 55 145 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3350 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    26 0 55 51 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3376 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 26 50 51 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3685 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 26 0 50 145 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3711 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_2130_0091 :
    rowColumnCheck integerGrams directData pair2130 91 = true :=
  row_decoded_column integerGrams directData pair2130 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130 pair0091 50 55 1 25 0 0 0 0 0 pair_query2130.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2130 pair0091 2130 91 162 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    1 25 55 153 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 25 1 55 59 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3375 ordered_query0122 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 1 25 50 59 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3686 ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 1 50 153 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3710 ordered_query0117 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_2130_0155 :
    rowColumnCheck integerGrams directData pair2130 155 = true :=
  row_decoded_column integerGrams directData pair2130 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130 pair0155 50 55 2 24 0 0 0 0 0 pair_query2130.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2130 pair0155 2130 155 162 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    2 24 55 25 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 24 2 55 187 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3374 ordered_query0189 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 2 24 50 187 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3687 ordered_query1658 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 2 50 25 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3709 ordered_query0184 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_2130_0218 :
    rowColumnCheck integerGrams directData pair2130 218 = true :=
  row_decoded_column integerGrams directData pair2130 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2130 pair0218 50 55 3 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2130.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair0218 2130 218 162 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 23 55 17 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3353 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 23 3 55 179 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3373 ordered_query0256 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 3 23 50 179 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3688 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    23 3 50 17 1 18 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3708 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0723 (by decide +kernel) )) scalar063_03)

theorem coefficient_2130_0468 :
    rowColumnCheck integerGrams directData pair2130 468 = true :=
  row_decoded_column integerGrams directData pair2130 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0468 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2130 pair0468 50 55 7 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2130.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair0468 2130 468 162 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 27 55 21 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3357 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    27 7 55 183 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3377 ordered_query0524 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 7 27 50 183 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3692
    ordered_query1859 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 7 50 21 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3712 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2130_0699 :
    rowColumnCheck integerGrams directData pair2130 699 = true :=
  row_decoded_column integerGrams directData pair2130 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0699 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2130 pair0699 50 55 11 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2130.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair0699 2130 699 162 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 28 55 85 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3361 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    28 11 55 247 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3378 ordered_query0792 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 11 28 50 247 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3696
    ordered_query1926 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 11 50 85 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3713 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2130_0914 :
    rowColumnCheck integerGrams directData pair2130 914 = true :=
  row_decoded_column integerGrams directData pair2130 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0914 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2130 pair0914 50 55 15 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2130.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair0914 2130 914 162 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 29 55 81 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3365 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    29 15 55 243 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3379 ordered_query1060 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 15 29 50 243 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3700
    ordered_query1993 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 15 50 81 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3714 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2130_0969 :
    rowColumnCheck integerGrams directData pair2130 969 = true :=
  row_decoded_column integerGrams directData pair2130 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130 pair0969 50 55 16 33 0 0 0 0 0 pair_query2130.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2130 pair0969 2130 969 162 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 16 33 55 147 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3366 ordered_query2266 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 33 16 55 49 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3383 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 33 50 49 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query2261
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 33 16 50 147 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3718 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2130_1018 :
    rowColumnCheck integerGrams directData pair2130 1018 = true :=
  row_decoded_column integerGrams directData pair2130 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair1018 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130
    pair1018 50 55 17 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2130.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2130 pair1018 2130 1018 162 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 17 32 55 155 3 10 6 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3367 ordered_query2199 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 32 17 55 57 3 10 6 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3382 ordered_query1194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 17 32 50 57 3 12 3 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3702
    ordered_query2194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 32 17 50 155 3 12 3
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3717 ordered_query1189 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2130_1066 :
    rowColumnCheck integerGrams directData pair2130 1066 = true :=
  row_decoded_column integerGrams directData pair2130 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair1066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2130 pair1066 50 55 18 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2130.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair1066 2130 1066 162 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 18 31 55 27 3 10 6 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3368 ordered_query2132 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    31 18 55 185 3 10 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3381 ordered_query1261 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 18 31 50 185 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3703 ordered_query2127 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 31 18 50 27 3 12 3 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3716 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_2130_1113 :
    rowColumnCheck integerGrams directData pair2130 1113 = true :=
  row_decoded_column integerGrams directData pair2130 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130 pair1113 50 55 19 30 0 0 0 0 0 pair_query2130.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2130 pair1113 2130 1113 162 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 19 30 55 19 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3369 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 30 19 55 177 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3380 ordered_query1328 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 19 30 50 177 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3704 ordered_query2060
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 19 50 19 2 18 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3715 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )) scalar065_10)

theorem coefficient_2130_1905 :
    rowColumnCheck integerGrams directData pair2130 1905 = true :=
  row_decoded_column integerGrams directData pair2130 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair1905 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2130 pair1905 50 55 40 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2130.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair1905 2130 1905 162 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 45 55 16 1 23 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3390 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 45 40 55 178 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3395 ordered_query2735
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 40 45 50 178 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3725 ordered_query3065 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 40 50 16 1 28 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3730 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_2130_2130 :
    rowColumnCheck integerGrams directData pair2130 2130 = true :=
  row_decoded_column integerGrams directData pair2130 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair2130 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2130
    pair2130 50 55 50 55 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2130.permutations pair_query2130.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2130 pair2130 2130 2130 162 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2130 pair_query2130 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 55 55 0 0 50 55 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3400 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55
    50 55 162 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3405 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 55 50 162 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3735
    ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 50 50 0 0 55 50 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3740 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3735 (by decide +kernel) )) scalar063_06)

theorem coefficient_2130_2255 :
    rowColumnCheck integerGrams directData pair2130 2255 = true :=
  row_decoded_column integerGrams directData pair2130 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair2255 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2130 pair2255 50 55 60 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2130.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair2130 pair2255 2130 2255 162 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2130
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 65 55 1 1 23 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 65 60 55 163 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3415 ordered_query4075 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 60 65 50 163 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3745 ordered_query4405 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    65 60 50 1 1 28 33 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3750 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_2131_0033 :
    rowColumnCheck integerGrams directData pair2131 33 = true :=
  row_decoded_column integerGrams directData pair2131 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0033 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2131 pair0033 50 56 0 33 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2131.permutations
    pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair0033 2131 33 160 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 33 56 145 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3350 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    33 0 56 49 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3383 ordered_query0056 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 33 50 49 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3752 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 33 0 50 145 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3785 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_2131_0098 :
    rowColumnCheck integerGrams directData pair2131 98 = true :=
  row_decoded_column integerGrams directData pair2131 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131 pair0098 50 56 1 32 0 0 0 0 0 pair_query2131.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2131 pair0098 2131 98 160 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    1 32 56 153 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 32 1 56 57 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3382 ordered_query0123 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 32 50 57 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3753 ordered_query2194
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 1 50 153 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3784 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_2131_0162 :
    rowColumnCheck integerGrams directData pair2131 162 = true :=
  row_decoded_column integerGrams directData pair2131 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131 pair0162 50 56 2 31 0 0 0 0 0 pair_query2131.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2131 pair0162 2131 162 160 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    2 31 56 25 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 31 2 56 185 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3381 ordered_query0190 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 31 50 185 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3754 ordered_query2127
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 2 50 25 2 16 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3783 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_2131_0225 :
    rowColumnCheck integerGrams directData pair2131 225 = true :=
  row_decoded_column integerGrams directData pair2131 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0225 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2131 pair0225 50 56 3 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2131.permutations
    pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair0225 2131 225 160 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 30 56 17 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3353 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 30 3 56 177 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3380 ordered_query0257 First066Data.first066_mixed_map177
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 30 50 177 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3755 ordered_query2060 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 30 3 50 17 1 19 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3782 ordered_query0251 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763 (by decide +kernel) )) scalar063_03)

theorem coefficient_2131_0475 :
    rowColumnCheck integerGrams directData pair2131 475 = true :=
  row_decoded_column integerGrams directData pair2131 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0475 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2131 pair0475 50 56 7 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2131.permutations
    pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair0475 2131 475 160 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 34 56 21 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3357 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    34 7 56 181 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3384 ordered_query0525 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 7 34 50 181 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3759
    ordered_query2328 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 7 50 21 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3786 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2131_0706 :
    rowColumnCheck integerGrams directData pair2131 706 = true :=
  row_decoded_column integerGrams directData pair2131 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0706 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2131 pair0706 50 56 11 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2131.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair0706 2131 706 160 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 35 56 85 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3361 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    35 11 56 245 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3385 ordered_query0793 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 11 35 50 245 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3763
    ordered_query2395 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 11 50 85 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3787 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2131_0921 :
    rowColumnCheck integerGrams directData pair2131 921 = true :=
  row_decoded_column integerGrams directData pair2131 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0921 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2131 pair0921 50 56 15 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2131.permutations
    pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair0921 2131 921 160 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 36 56 81 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3365 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    36 15 56 241 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3386 ordered_query1061 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 15 36 50 241 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3767
    ordered_query2462 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 15 50 81 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3788 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2131_0962 :
    rowColumnCheck integerGrams directData pair2131 962 = true :=
  row_decoded_column integerGrams directData pair2131 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131 pair0962 50 56 16 26 0 0 0 0 0 pair_query2131.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2131 pair0962 2131 962 160 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 16 26 56 147 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3366 ordered_query1798 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 26 16 56 51 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3376 ordered_query1128 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 16 26 50 51 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3768 ordered_query1792
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 26 16 50 147 3 13 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3778 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2131_1011 :
    rowColumnCheck integerGrams directData pair2131 1011 = true :=
  row_decoded_column integerGrams directData pair2131 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1011 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2131 pair1011 50 56 17 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2131.permutations
    pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair1011 2131 1011 160 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 17 25 56 155 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3367 ordered_query1731 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    25 17 56 59 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3375 ordered_query1195 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 17 25 50 59 3 13 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3769
    ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 25 17 50 155 3 13 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3777 ordered_query1189 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237
    (by decide +kernel) )) scalar063_02)

theorem coefficient_2131_1059 :
    rowColumnCheck integerGrams directData pair2131 1059 = true :=
  row_decoded_column integerGrams directData pair2131 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1059 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131
    pair1059 50 56 18 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2131.permutations pair_query1059.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2131 pair1059 2131 1059 160 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query1059 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 18 24 56 27 3 10 5 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3368 ordered_query1664 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 24 18 56 187 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3374 ordered_query1262 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 18 24 50 187 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3770 ordered_query1658
    mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 24 18 50 27 3 13 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3776 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) )) scalar063_01)

theorem coefficient_2131_1106 :
    rowColumnCheck integerGrams directData pair2131 1106 = true :=
  row_decoded_column integerGrams directData pair2131 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131 pair1106 50 56 19 23 0 0 0 0 0 pair_query2131.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2131 pair1106 2131 1106 160 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 19 23 56 19 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3369 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 23 19 56 179 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3373 ordered_query1329 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 19 23 50 179 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3771 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 19 50 19 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3775 ordered_query1323
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )) scalar065_10)

theorem coefficient_2131_1906 :
    rowColumnCheck integerGrams directData pair2131 1906 = true :=
  row_decoded_column integerGrams directData pair2131 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1906 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2131 pair1906 50 56 40 46 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2131.permutations
    pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair1906 2131 1906 160 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 46 56 16 1 23 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3390 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0959 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 46 40 56 176 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3396 ordered_query2736
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 40 46 50 176 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3792 ordered_query3132 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 40 50 16 1 29 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3798 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1193 (by decide +kernel) )) scalar063_00)

theorem coefficient_2131_2131 :
    rowColumnCheck integerGrams directData pair2131 2131 = true :=
  row_decoded_column integerGrams directData pair2131 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair2131 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2131
    pair2131 50 56 50 56 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2131.permutations pair_query2131.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2131 pair2131 2131 2131 160 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2131 pair_query2131 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 56 56 0 0 50 56 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3400 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 56
    50 56 160 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3406 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 56 50 160 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3802 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 56 50 50 0 0 56 50 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3808 ordered_query3400 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3802 (by decide +kernel) )) scalar063_06)

theorem coefficient_2131_2256 :
    rowColumnCheck integerGrams directData pair2131 2256 = true :=
  row_decoded_column integerGrams directData pair2131 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair2256 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2131 pair2256 50 56 60 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2131.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair2131 pair2256 2131 2256 160 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2131
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 66 56 1 1 23 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0959 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 66 60 56 161 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3416 ordered_query4076 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 60 66 50 161 3 15 17 18 1 1 (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3812 ordered_query4472 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 66 60 50 1 1 29 33 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3818 ordered_query4070
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1193 (by decide +kernel) )) scalar063_00)

theorem coefficient_2132_0040 :
    rowColumnCheck integerGrams directData pair2132 40 = true :=
  row_decoded_column integerGrams directData pair2132 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair0040 50 57 0 40 0 0 0 0 0 pair_query2132.permutations pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair0040 2132 40 129 2 11 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0
    40 57 145 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3350 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 40 0 57 16 1 23 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 40 50 16 1 10 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3819 ordered_query2730
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 0 50 145 2 24 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3859 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_0105 :
    rowColumnCheck integerGrams directData pair2132 105 = true :=
  row_decoded_column integerGrams directData pair2132 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0105 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2132 pair0105 50 57 1 39 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query2132.permutations
    pair_query0105.permutations (row_hnum_of_cached_queries integerGrams directData pair2132 pair0105 2132 105 129 2 11 9 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2132
    pair_query0105 holo_map129 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 39 57 153 2 19 21 28 (-1) (-1) (-34242231940427512342629963675)
    (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3351 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 39 1 57 24 2 23 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3389 ordered_query0124
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 39 50 24 2 10 26 28 1 (-1)
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3820 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 1 50 153 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3858
    ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) )) scalar056_03)

theorem coefficient_2132_0169 :
    rowColumnCheck integerGrams directData pair2132 169 = true :=
  row_decoded_column integerGrams directData pair2132 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0169 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132
    pair0169 50 57 2 38 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query2132.permutations pair_query0169.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2132 pair0169 2132 169 129 2 11 8 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0169 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 38 57 25 2 19 21 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query3352 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 2 57 152 2 23 1 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3388 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 38 50 152 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3821
    ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 2 50 25 2 24 8 28
    (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3857 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0680
    (by decide +kernel) )) scalar056_08)

theorem coefficient_2132_0232 :
    rowColumnCheck integerGrams directData pair2132 232 = true :=
  row_decoded_column integerGrams directData pair2132 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair0232 50 57 3 37 0 0 0 0 0 pair_query2132.permutations pair_query0232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair0232 2132 232 129 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0232 holo_map129 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3
    37 57 17 1 13 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3353 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 37 3 57 144 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3387 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 37 50 144 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3822 ordered_query2529
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 3 50 17 1 30 3 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3856 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1203 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_0482 :
    rowColumnCheck integerGrams directData pair2132 482 = true :=
  row_decoded_column integerGrams directData pair2132 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0482 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair0482 50 57 7 41 0 0 0 0 0 pair_query2132.permutations pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair0482 2132 482 129 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7
    41 57 21 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3357 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 41 7 57 148 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3391 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 41 50 148 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 7 50 21 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query0519 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_0713 :
    rowColumnCheck integerGrams directData pair2132 713 = true :=
  row_decoded_column integerGrams directData pair2132 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0713 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair0713 50 57 11 42 0 0 0 0 0 pair_query2132.permutations pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair0713 2132 713 129 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    11 42 57 85 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3361 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 42 11 57 212 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3392 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 42 50 212 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 11 50 85 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query0787 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_0928 :
    rowColumnCheck integerGrams directData pair2132 928 = true :=
  row_decoded_column integerGrams directData pair2132 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair0928 50 57 15 43 0 0 0 0 0 pair_query2132.permutations pair_query0928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair0928 2132 928 129 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0928 holo_map129 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    15 43 57 81 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3365 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 43 15 57 208 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3393 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 43 50 208 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3834 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 15 50 81 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3862 ordered_query1055 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_1127 :
    rowColumnCheck integerGrams directData pair2132 1127 = true :=
  row_decoded_column integerGrams directData pair2132 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair1127 50 57 19 44 0 0 0 0 0 pair_query2132.permutations pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair1127 2132 1127 129 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    19 44 57 19 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3369 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 44 19 57 146 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3394 ordered_query1330 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 19 44 50 146 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3838 ordered_query2998
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 19 50 19 2 24 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3863 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_1436 :
    rowColumnCheck integerGrams directData pair2132 1436 = true :=
  row_decoded_column integerGrams directData pair2132 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1436 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair1436 50 57 26 45 0 0 0 0 0 pair_query2132.permutations pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair1436 2132 1436 129 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    26 45 57 51 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3376 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 45 26 57 178 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3395 ordered_query1799 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 26 45 50 178 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3845 ordered_query3065
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 26 50 51 2 24 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3864 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_1696 :
    rowColumnCheck integerGrams directData pair2132 1696 = true :=
  row_decoded_column integerGrams directData pair2132 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1696 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair1696 50 57 33 46 0 0 0 0 0 pair_query2132.permutations pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair1696 2132 1696 129 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    33 46 57 49 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3383 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 46 33 57 176 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3396 ordered_query2268 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33 46 50 176 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3852 ordered_query3132
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 33 50 49 2 24 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3865 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_2081 :
    rowColumnCheck integerGrams directData pair2132 2081 = true :=
  row_decoded_column integerGrams directData pair2132 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2081 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2132 pair2081 50 57 47 60 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query2132.permutations
    pair_query2081.permutations (row_hnum_of_cached_queries integerGrams directData pair2132 pair2081 2132 2081 129 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2132 pair_query2081 holo_map129 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 60 57 128 1 18 19 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3397 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0739 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 60 47 57 1 1 23 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3410 ordered_query3206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0940 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 60 50 1 1 30 33 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3866 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 47 50 128 1 9 8 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3879
    ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0368 (by decide +kernel) )) scalar056_09)

theorem coefficient_2132_2099 :
    rowColumnCheck integerGrams directData pair2132 2099 = true :=
  row_decoded_column integerGrams directData pair2132 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair2099 50 57 48 59 0 0 0 0 0 pair_query2132.permutations pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair2099 2132 2099 129 2 11 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 48 59 57 136 1 38 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 59 48 57 9 2 23 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3409 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 59 50 9 2 24 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3867 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 48 50 136 1 9 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query3266
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_2132_2116 :
    rowColumnCheck integerGrams directData pair2132 2116 = true :=
  row_decoded_column integerGrams directData pair2132 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2132 pair2116 50 57 49 58 0 0 0 0 0 pair_query2132.permutations pair_query2116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2132 pair2116 2132 2116 129 2 11 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2116 holo_map129 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    50 49 58 57 8 1 38 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 58 49 57 137 2 23 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3408 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 58 50 137 2 24 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3868 ordered_query3936 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 49 50 8 1 9 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877
    ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0388 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
