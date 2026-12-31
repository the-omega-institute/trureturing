/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002.coefficient_0139_1651
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0139_1651 :
    rowColumnCheck integerGrams directData pair0139 1651 = true :=
  row_decoded_column integerGrams directData pair0139 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair1651 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair1651 2 8 32 35 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair1651 139 1651 204 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 35 8 32 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 35 32 8 236 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0169 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 32 35 2 236 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0568 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 32 2 32 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0571 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

theorem coefficient_0139_1875 :
    rowColumnCheck integerGrams directData pair0139 1875 = true :=
  row_decoded_column integerGrams directData pair0139 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair1875 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair1875 2 8 39 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair1875 139 1875 204 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 42 8 1 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 42 39 8 205 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0176 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 39 42 2 205 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0575 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 39 2 1 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0578 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

theorem coefficient_0139_2110 :
    rowColumnCheck integerGrams directData pair0139 2110 = true :=
  row_decoded_column integerGrams directData pair0139 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair2110 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair2110 2 8 49 52 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair2110 139 2110 204 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 52 8 17 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 52 49 8 221 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0186 ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49 52 2 221 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0585 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    52 49 2 17 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0588 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

theorem coefficient_0139_2245 :
    rowColumnCheck integerGrams directData pair0139 2245 = true :=
  row_decoded_column integerGrams directData pair0139 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0139 pair2245 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0139 pair2245 2 8 59 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0139.permutations
    pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData pair0139 pair2245 139 2245 204 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0139
    pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 62 8 16 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4162 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 62 59 8 220 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0196 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 59 62 2 220 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0595 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    62 59 2 16 1 5 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0212 (by decide +kernel) )) scalar063_03)

theorem coefficient_0140_0011 :
    rowColumnCheck integerGrams directData pair0140 11 = true :=
  row_decoded_column integerGrams directData pair0140 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair0011 2 9 0 11 0 0 0 0 0 pair_query0140.permutations pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair0011 140 11 196 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    11 9 136 1 10 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query0746 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0432 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 11 0 9 76 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0009 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 0 11 2 76 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0603 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 11 0 2 136 1 22 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0614 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0880 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_0076 :
    rowColumnCheck integerGrams directData pair0140 76 = true :=
  row_decoded_column integerGrams directData pair0140 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0076 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0140 pair0076 2 9 1 10 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0140.permutations
    pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData pair0140 pair0076 140 76 196 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0140 pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 10 9 128 1 20 22 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0679 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 10 1 9 68 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0076 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 1 10 2 68 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0604 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 9 10 1 2 128 1 32 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0613 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310 (by decide +kernel) )) scalar030_02)

theorem coefficient_0140_0140 :
    rowColumnCheck integerGrams directData pair0140 140 = true :=
  row_decoded_column integerGrams directData pair0140 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0140 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0140 pair0140 2 9 2 9 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0140.permutations
    pair_query0140.permutations (row_hnum_of_cached_queries integerGrams directData pair0140 pair0140 140 140 196 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0140
    pair_query0140 holo_map196 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 9 9 0 0 2 9 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0612 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0143 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 9 2 9 196 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0143 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 2 9 2 196 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0605 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9
    9 2 2 0 0 9 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0612 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0605 (by decide +kernel) )) scalar047_03)

theorem coefficient_0140_0203 :
    rowColumnCheck integerGrams directData pair0140 203 = true :=
  row_decoded_column integerGrams directData pair0140 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair0203 2 9 3 8 0 0 0 0 0 pair_query0140.permutations pair_query0203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair0203 140 203 196 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query0203 holo_map196 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    8 9 8 1 20 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0545 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 8 3 9 204 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0210 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 9 3 8 2 204 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0606 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 8 3 2 8 1 12 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0611 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_0273 :
    rowColumnCheck integerGrams directData pair0140 273 = true :=
  row_decoded_column integerGrams directData pair0140 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0273 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140
    pair0273 2 9 4 15 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0140.permutations pair_query0273.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0140 pair0273 140 273 196 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0140 pair_query0273
    holo_map196 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 15 9 140 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0138 ordered_query1014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 4 9 72 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0277 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 4 15 2 72 2 21 19 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0607
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 15 4 2 140 2 22 10 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0618 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0140_0334 :
    rowColumnCheck integerGrams directData pair0140 334 = true :=
  row_decoded_column integerGrams directData pair0140 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair0334 2 9 5 14 0 0 0 0 0 pair_query0140.permutations pair_query0334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair0334 140 334 196 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query0334 holo_map196 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    5 14 9 132 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0947 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 5 9 64 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0344 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 5 14 2 64 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0608 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 14 5 2 132 2 23 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0617 ordered_query0337
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_0394 :
    rowColumnCheck integerGrams directData pair0140 394 = true :=
  row_decoded_column integerGrams directData pair0140 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0394 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair0394 2 9 6 13 0 0 0 0 0 pair_query0140.permutations pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair0394 140 394 196 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    6 13 9 4 1 2 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 13 6 9 192 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0411 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 6 13 2 192 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0609 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 13 6 2 4 1 21 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0616 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_0453 :
    rowColumnCheck integerGrams directData pair0140 453 = true :=
  row_decoded_column integerGrams directData pair0140 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair0453 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0140 pair0453 2 9 7 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0140.permutations
    pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData pair0140 pair0453 140 453 196 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0140
    pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7 12 9 12 2 8 24 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0141 ordered_query0813 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    12 7 9 200 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0146 ordered_query0478 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 7 12 2 200 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0610
    ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 12 7 2 12 2 21 19 28 1 1
    (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0615 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0140_1104 :
    rowColumnCheck integerGrams directData pair0140 1104 = true :=
  row_decoded_column integerGrams directData pair0140 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair1104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair1104 2 9 19 21 0 0 0 0 0 pair_query0140.permutations pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair1104 140 1104 196 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 21 9 10 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query1416 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 21 19 9 206 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1282 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 19 21 2 206 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0622 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 21 19 2 10 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0624 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_1419 :
    rowColumnCheck integerGrams directData pair0140 1419 = true :=
  row_decoded_column integerGrams directData pair0140 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair1419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair1419 2 9 26 28 0 0 0 0 0 pair_query0140.permutations pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair1419 140 1419 196 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 28 9 42 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1885 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 26 9 238 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1751 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 26 28 2 238 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0629 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 28 26 2 42 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0631 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_1685 :
    rowColumnCheck integerGrams directData pair0140 1685 = true :=
  row_decoded_column integerGrams directData pair0140 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair1685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair1685 2 9 33 35 0 0 0 0 0 pair_query0140.permutations pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair1685 140 1685 196 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 35 9 40 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query2354 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 33 9 236 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query2220 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 33 35 2 236 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0636 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 35 33 2 40 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0638 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_1902 :
    rowColumnCheck integerGrams directData pair0140 1902 = true :=
  row_decoded_column integerGrams directData pair0140 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair1902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair1902 2 9 40 42 0 0 0 0 0 pair_query0140.permutations pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair1902 140 1902 196 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 42 9 9 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query2823 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 42 40 9 205 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query2689 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 40 42 2 205 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0643 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 42 40 2 9 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0645 ordered_query2682 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_2127 :
    rowColumnCheck integerGrams directData pair0140 2127 = true :=
  row_decoded_column integerGrams directData pair0140 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair2127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair2127 2 9 50 52 0 0 0 0 0 pair_query0140.permutations pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair2127 140 2127 196 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 52 9 25 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3493 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 50 9 221 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3359 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 50 52 2 221 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0653 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 52 50 2 25 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0655 ordered_query3352 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0140_2252 :
    rowColumnCheck integerGrams directData pair0140 2252 = true :=
  row_decoded_column integerGrams directData pair0140 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0140 pair2252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0140 pair2252 2 9 60 62 0 0 0 0 0 pair_query0140.permutations pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0140 pair2252 140 2252 196 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0140 pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 62 9 24 2 8 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4163 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 60 9 220 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query4029 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 60 62 2 220 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0663 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 9 62 60 2 24 2 3 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0665 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_0008 :
    rowColumnCheck integerGrams directData pair0141 8 = true :=
  row_decoded_column integerGrams directData pair0141 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0008 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0141 pair0008 2 10 0 8 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0141.permutations
    pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData pair0141 pair0008 141 8 68 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0141
    pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 8 10 136 1 10 2 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    8 0 10 204 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0142 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 8 2 204 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0670
    ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 0 2 136 1 12 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0678 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0480
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0141_0075 :
    rowColumnCheck integerGrams directData pair0141 75 = true :=
  row_decoded_column integerGrams directData pair0141 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0075 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0141 pair0075 2 10 1 9 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0141.permutations
    pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData pair0141 pair0075 141 75 68 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0141
    pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 9 10 128 1 20 32 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 9 1 10 196 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0143 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 9 2 196 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0671 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 9 1 2 128 1 22 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0679 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910 (by decide +kernel) )) scalar057_01)

theorem coefficient_0141_0141 :
    rowColumnCheck integerGrams directData pair0141 141 = true :=
  row_decoded_column integerGrams directData pair0141 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0141 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0141 pair0141 2 10 2 10 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0141.permutations
    pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData pair0141 pair0141 141 141 68 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0141
    pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 10 10 0 0 2 10 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0144 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 10 2 10 68 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 10 2 68 1 12 12 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    10 2 2 0 0 10 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0680 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0672 (by decide +kernel) )) scalar057_06)

theorem coefficient_0141_0206 :
    rowColumnCheck integerGrams directData pair0141 206 = true :=
  row_decoded_column integerGrams directData pair0141 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0206 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0141 pair0206 2 10 3 11 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0141.permutations
    pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData pair0141 pair0206 141 206 68 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0141
    pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 11 10 8 1 20 32 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 3 10 76 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0145 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 11 2 76 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0673
    ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 3 2 8 1 22 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0681 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0141_0270 :
    rowColumnCheck integerGrams directData pair0141 270 = true :=
  row_decoded_column integerGrams directData pair0141 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair0270 2 10 4 12 0 0 0 0 0 pair_query0141.permutations pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair0270 141 270 68 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4
    12 10 140 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 12 4 10 200 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 12 2 200 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 12 4 2 140 2 21 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0270 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_0333 :
    rowColumnCheck integerGrams directData pair0141 333 = true :=
  row_decoded_column integerGrams directData pair0141 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair0333 2 10 5 13 0 0 0 0 0 pair_query0141.permutations pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair0333 141 333 68 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    13 10 132 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 13 5 10 192 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 13 2 192 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 5 2 132 2 22 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0337
    mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_0395 :
    rowColumnCheck integerGrams directData pair0141 395 = true :=
  row_decoded_column integerGrams directData pair0141 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair0395 2 10 6 14 0 0 0 0 0 pair_query0141.permutations pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair0395 141 395 68 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    14 10 4 1 2 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 14 6 10 64 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 14 2 64 1 22 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 6 2 4 1 22 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_0456 :
    rowColumnCheck integerGrams directData pair0141 456 = true :=
  row_decoded_column integerGrams directData pair0141 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair0456 2 10 7 15 0 0 0 0 0 pair_query0141.permutations pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair0456 141 456 68 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    15 10 12 2 8 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 15 7 10 72 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 15 2 72 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 7 2 12 2 22 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_0957 :
    rowColumnCheck integerGrams directData pair0141 957 = true :=
  row_decoded_column integerGrams directData pair0141 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair0957 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair0957 2 10 16 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query0957.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair0957 141 957 68 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query0957 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 21 10 138 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 21 16 10 206 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 16 21 2 206 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1409 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 16 2 138 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0691 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_1152 :
    rowColumnCheck integerGrams directData pair0141 1152 = true :=
  row_decoded_column integerGrams directData pair0141 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair1152 2 10 20 22 0 0 0 0 0 pair_query0141.permutations pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair1152 141 1152 68 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 22 10 142 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 20 10 202 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 22 2 202 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 20 2 142 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_1293 :
    rowColumnCheck integerGrams directData pair0141 1293 = true :=
  row_decoded_column integerGrams directData pair0141 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1293 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair1293 2 10 23 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query1293.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair1293 141 1293 68 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1293 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 28 10 170 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 28 23 10 238 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 23 28 2 238 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1878 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 23 2 170 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_1460 :
    rowColumnCheck integerGrams directData pair0141 1460 = true :=
  row_decoded_column integerGrams directData pair0141 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair1460 2 10 27 29 0 0 0 0 0 pair_query0141.permutations pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair1460 141 1460 68 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    27 29 10 174 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 27 10 234 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 29 2 234 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 27 2 174 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0699 ordered_query1811 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_1580 :
    rowColumnCheck integerGrams directData pair0141 1580 = true :=
  row_decoded_column integerGrams directData pair0141 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1580 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair1580 2 10 30 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query1580.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair1580 141 1580 68 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1580 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 35 10 168 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 35
    30 10 236 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0169 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 30 35 2 236 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0700
    ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 30 2 168 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0705 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_1719 :
    rowColumnCheck integerGrams directData pair0141 1719 = true :=
  row_decoded_column integerGrams directData pair0141 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair1719 2 10 34 36 0 0 0 0 0 pair_query0141.permutations pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair1719 141 1719 68 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    34 36 10 172 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 34 10 232 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 36 2 232 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 36 34 2 172 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0706 ordered_query2280 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_1818 :
    rowColumnCheck integerGrams directData pair0141 1818 = true :=
  row_decoded_column integerGrams directData pair0141 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1818 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair1818 2 10 37 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query1818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair1818 141 1818 68 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1818 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 42 10 137 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 42 37 10 205 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0176 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 37 42 2 205 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0707 ordered_query2816 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 37 2 137 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0712 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_1929 :
    rowColumnCheck integerGrams directData pair0141 1929 = true :=
  row_decoded_column integerGrams directData pair0141 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair1929 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair1929 2 10 41 43 0 0 0 0 0 pair_query0141.permutations pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair1929 141 1929 68 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 43 10 141 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 41 10 201 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 43 2 201 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 41 2 141 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0713 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_2073 :
    rowColumnCheck integerGrams directData pair0141 2073 = true :=
  row_decoded_column integerGrams directData pair0141 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2073 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair2073 2 10 47 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query2073.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair2073 141 2073 68 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2073 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 52 10 153 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 52 47 10 221 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 47 52 2 221 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0717 ordered_query3486 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 47 2 153 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0722 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_2144 :
    rowColumnCheck integerGrams directData pair0141 2144 = true :=
  row_decoded_column integerGrams directData pair0141 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair2144 2 10 51 53 0 0 0 0 0 pair_query0141.permutations pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair2144 141 2144 68 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    51 53 10 157 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 51 10 217 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 53 2 217 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 51 2 157 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0723 ordered_query3419 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0141_2228 :
    rowColumnCheck integerGrams directData pair0141 2228 = true :=
  row_decoded_column integerGrams directData pair0141 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141
    pair2228 2 10 57 62 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0141.permutations pair_query2228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0141 pair2228 141 2228 68 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2228 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 62 10 152 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 62
    57 10 220 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0196 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 57 62 2 220 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0727
    ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 57 2 152 2 3 10 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0732 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0141_2259 :
    rowColumnCheck integerGrams directData pair0141 2259 = true :=
  row_decoded_column integerGrams directData pair0141 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0141 pair2259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0141 pair2259 2 10 61 63 0 0 0 0 0 pair_query0141.permutations pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0141 pair2259 141 2259 68 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0141 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    61 63 10 156 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 61 10 216 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 63 2 216 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 63 61 2 156 3 5 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0733 ordered_query4089 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_0009 :
    rowColumnCheck integerGrams directData pair0142 9 = true :=
  row_decoded_column integerGrams directData pair0142 pair0009 9 pair_query0009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair0009 2 11 0 9 0 0 0 0 0 pair_query0142.permutations pair_query0009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair0009 142 9 76 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0009 holo_map076 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 9 11
    136 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 9 0 11 196 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 0 9 2 196 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0737 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 0 2 136 1 32 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_0074 :
    rowColumnCheck integerGrams directData pair0142 74 = true :=
  row_decoded_column integerGrams directData pair0142 pair0074 74 pair_query0074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair0074 2 11 1 8 0 0 0 0 0 pair_query0142.permutations pair_query0074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair0074 142 74 76 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0074 holo_map076 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 8 11
    128 1 20 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0802 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 8 1 11 204 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 11 1 8 2 204 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 1 2 128 1 12 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0510 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_0142 :
    rowColumnCheck integerGrams directData pair0142 142 = true :=
  row_decoded_column integerGrams directData pair0142 pair0142 142 pair_query0142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0142 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0142 pair0142 2 11 2 11 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0142.permutations
    pair_query0142.permutations (row_hnum_of_cached_queries integerGrams directData pair0142 pair0142 142 142 76 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0142
    pair_query0142 holo_map076 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 11 11 0 0 2 11 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0145 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 11 2 11 76 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2 11 2 76 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0739 ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    11 2 2 0 0 11 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0748 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0739 (by decide +kernel) )) scalar047_03)

theorem coefficient_0142_0205 :
    rowColumnCheck integerGrams directData pair0142 205 = true :=
  row_decoded_column integerGrams directData pair0142 pair0205 205 pair_query0205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0205 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0142 pair0205 2 11 3 10 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0142.permutations
    pair_query0205.permutations (row_hnum_of_cached_queries integerGrams directData pair0142 pair0205 142 205 76 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0142
    pair_query0205 holo_map076 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 10 11 8 1 20 22 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0822 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    10 3 11 68 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 10 2 68 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0740
    ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 3 2 8 1 32 30 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0747 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1310
    (by decide +kernel) )) scalar030_02)

theorem coefficient_0142_0271 :
    rowColumnCheck integerGrams directData pair0142 271 = true :=
  row_decoded_column integerGrams directData pair0142 pair0271 271 pair_query0271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0271 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0142 pair0271 2 11 4 13 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0142.permutations
    pair_query0271.permutations (row_hnum_of_cached_queries integerGrams directData pair0142 pair0271 142 271 76 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0142
    pair_query0271 holo_map076 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 13 11 140 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0138 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    13 4 11 192 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0147 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 13 2 192 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0741 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    13 4 2 140 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0750 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0142_0332 :
    rowColumnCheck integerGrams directData pair0142 332 = true :=
  row_decoded_column integerGrams directData pair0142 pair0332 332 pair_query0332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0332 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142
    pair0332 2 11 5 12 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0142.permutations pair_query0332.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0142 pair0332 142 332 76 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0332 holo_map076
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 12 11 132 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0139 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 5 11 200 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 12 2 200 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0742 ordered_query0806 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 12 5 2 132 2 21 19 28 1 (-1) (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0749 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_01)

theorem coefficient_0142_0396 :
    rowColumnCheck integerGrams directData pair0142 396 = true :=
  row_decoded_column integerGrams directData pair0142 pair0396 396 pair_query0396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair0396 2 11 6 15 0 0 0 0 0 pair_query0142.permutations pair_query0396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair0396 142 396 76 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0396 holo_map076 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    15 11 4 1 2 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 15 6 11 72 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 15 2 72 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0743 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 6 2 4 1 23 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_0455 :
    rowColumnCheck integerGrams directData pair0142 455 = true :=
  row_decoded_column integerGrams directData pair0142 pair0455 455 pair_query0455.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair0455 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair0455 2 11 7 14 0 0 0 0 0 pair_query0142.permutations pair_query0455.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair0455 142 455 76 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query0455 holo_map076 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    14 11 12 2 8 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 14 7 11 64 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 14 2 64 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 7 2 12 2 23 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0751 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_1007 :
    rowColumnCheck integerGrams directData pair0142 1007 = true :=
  row_decoded_column integerGrams directData pair0142 pair1007 1007 pair_query1007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair1007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair1007 2 11 17 21 0 0 0 0 0 pair_query0142.permutations pair_query1007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair1007 142 1007 76 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query1007 holo_map076 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17
    21 11 130 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 21 17 11 206 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 21 2 206 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0754 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 17 2 130 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query1141 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_1336 :
    rowColumnCheck integerGrams directData pair0142 1336 = true :=
  row_decoded_column integerGrams directData pair0142 pair1336 1336 pair_query1336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair1336 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair1336 2 11 24 28 0 0 0 0 0 pair_query0142.permutations pair_query1336.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair1336 142 1336 76 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query1336 holo_map076 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    28 11 162 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 24 11 238 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 28 2 238 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0761 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 24 2 162 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query1610 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_1616 :
    rowColumnCheck integerGrams directData pair0142 1616 = true :=
  row_decoded_column integerGrams directData pair0142 pair1616 1616 pair_query1616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair1616 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair1616 2 11 31 35 0 0 0 0 0 pair_query0142.permutations pair_query1616.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair1616 142 1616 76 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query1616 holo_map076 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31
    35 11 160 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 31 11 236 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 35 2 236 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0768 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 31 2 160 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_1847 :
    rowColumnCheck integerGrams directData pair0142 1847 = true :=
  row_decoded_column integerGrams directData pair0142 pair1847 1847 pair_query1847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair1847 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair1847 2 11 38 42 0 0 0 0 0 pair_query0142.permutations pair_query1847.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair1847 142 1847 76 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query1847 holo_map076 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    42 11 129 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 42 38 11 205 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 42 2 205 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0775 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 38 2 129 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0779 ordered_query2548 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_2092 :
    rowColumnCheck integerGrams directData pair0142 2092 = true :=
  row_decoded_column integerGrams directData pair0142 pair2092 2092 pair_query2092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair2092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair2092 2 11 48 52 0 0 0 0 0 pair_query0142.permutations pair_query2092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair2092 142 2092 76 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query2092 holo_map076 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    52 11 145 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 48 11 221 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3227 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 52 2 221 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0785 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 48 2 145 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0789 ordered_query3218 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0142_2237 :
    rowColumnCheck integerGrams directData pair0142 2237 = true :=
  row_decoded_column integerGrams directData pair0142 pair2237 2237 pair_query2237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0142 pair2237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0142 pair2237 2 11 58 62 0 0 0 0 0 pair_query0142.permutations pair_query2237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0142 pair2237 142 2237 76 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0142 pair_query2237 holo_map076 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    62 11 144 2 8 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 58 11 220 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 58 62 2 220 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0795 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 58 2 144 2 3 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0799 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0103 (by decide +kernel) )) scalar065_10)

theorem coefficient_0143_0014 :
    rowColumnCheck integerGrams directData pair0143 14 = true :=
  row_decoded_column integerGrams directData pair0143 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0014 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0143 pair0014 2 12 0 14 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0143.permutations
    pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair0014 143 14 200 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 14 12 136 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    14 0 12 64 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0148 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 14 2 64 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0804
    ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 0 2 136 1 3 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0818 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0120
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0143_0081 :
    rowColumnCheck integerGrams directData pair0143 81 = true :=
  row_decoded_column integerGrams directData pair0143 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143 pair0081 2 12 1 15 0 0 0 0 0 pair_query0143.permutations pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0143 pair0081 143 81 200 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    15 12 128 1 20 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 15 1 12 72 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 15 2 72 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0805 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 1 2 128 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )) scalar065_10)

theorem coefficient_0143_0143 :
    rowColumnCheck integerGrams directData pair0143 143 = true :=
  row_decoded_column integerGrams directData pair0143 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0143 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143
    pair0143 2 12 2 12 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0143.permutations pair_query0143.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0143 pair0143 143 143 200 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0143 holo_map200 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 12 12 0 0 2 12 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 2 12 200 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 12 2 200 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0806
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 2 2 0 0 12 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0806 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0143_0208 :
    rowColumnCheck integerGrams directData pair0143 208 = true :=
  row_decoded_column integerGrams directData pair0143 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143 pair0208 2 12 3 13 0 0 0 0 0 pair_query0143.permutations pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0143 pair0208 143 208 200 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    13 12 8 1 20 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 13 3 12 192 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 13 2 192 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0807 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 3 2 8 1 3 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )) scalar065_10)

theorem coefficient_0143_0268 :
    rowColumnCheck integerGrams directData pair0143 268 = true :=
  row_decoded_column integerGrams directData pair0143 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0268 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143 pair0268 2 12 4 10 0 0 0 0 0 pair_query0143.permutations pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0143 pair0268 143 268 200 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    4 10 12 140 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0138 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 10 4 12 68 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 10 2 68 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 4 2 140 2 24 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0814 ordered_query0270 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0143_0331 :
    rowColumnCheck integerGrams directData pair0143 331 = true :=
  row_decoded_column integerGrams directData pair0143 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0331 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143
    pair0331 2 12 5 11 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0143.permutations pair_query0331.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0143 pair0331 143 331 200 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0331 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 11 12 132 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0139 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11 5 12 76 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0145 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 11 2 76 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0809 ordered_query0739
    mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 5 2 132 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

theorem coefficient_0143_0389 :
    rowColumnCheck integerGrams directData pair0143 389 = true :=
  row_decoded_column integerGrams directData pair0143 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0389 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0143 pair0389 2 12 6 8 0 0 0 0 0 pair_query0143.permutations pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0143 pair0389 143 389 200 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0143 pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    6 8 12 4 1 2 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 8 6 12 204 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0142 ordered_query0414 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 8 2 204 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 6 2 4 1 30 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) )) scalar065_10)

theorem coefficient_0143_0450 :
    rowColumnCheck integerGrams directData pair0143 450 = true :=
  row_decoded_column integerGrams directData pair0143 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair0450 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0143 pair0450 2 12 7 9 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0143.permutations
    pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair0450 143 450 200 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7 9 12 12 2 8 21 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0141 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    9 7 12 196 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0143 ordered_query0481 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 9 2 196 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0811 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    9 7 2 12 2 24 19 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0813 ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) )) scalar056_12)

theorem coefficient_0143_1057 :
    rowColumnCheck integerGrams directData pair0143 1057 = true :=
  row_decoded_column integerGrams directData pair0143 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair1057 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair1057 2 12 18 22 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair1057 143 1057 200 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 22 12 2 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 22 18 12 202 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0156 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 18 22 2 202 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0822 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 18 2 2 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0826 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0143_1379 :
    rowColumnCheck integerGrams directData pair0143 1379 = true :=
  row_decoded_column integerGrams directData pair0143 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair1379 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair1379 2 12 25 29 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair1379 143 1379 200 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 29 12 34 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 29 25 12 234 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0163 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 25 29 2 234 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0829 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 25 2 34 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0833 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0143_1652 :
    rowColumnCheck integerGrams directData pair0143 1652 = true :=
  row_decoded_column integerGrams directData pair0143 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair1652 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair1652 2 12 32 36 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair1652 143 1652 200 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 36 12 32 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 36 32 12 232 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0170 ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 32 36 2 232 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0836 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    36 32 2 32 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0840 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0143_1876 :
    rowColumnCheck integerGrams directData pair0143 1876 = true :=
  row_decoded_column integerGrams directData pair0143 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair1876 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair1876 2 12 39 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair1876 143 1876 200 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 43 12 1 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 43 39 12 201 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0177 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 39 43 2 201 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0843 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 39 2 1 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0847 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0143_2111 :
    rowColumnCheck integerGrams directData pair0143 2111 = true :=
  row_decoded_column integerGrams directData pair0143 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair2111 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair2111 2 12 49 53 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query2111.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair2111 143 2111 200 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query2111 holo_map200 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 53 12 17 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 53 49 12 217 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0187 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49 53 2 217 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0853 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 49 2 17 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0857 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0143_2246 :
    rowColumnCheck integerGrams directData pair0143 2246 = true :=
  row_decoded_column integerGrams directData pair0143 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0143 pair2246 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0143 pair2246 2 12 59 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0143.permutations
    pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData pair0143 pair2246 143 2246 200 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0143
    pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 63 12 16 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4233 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 63 59 12 216 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0197 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 59 63 2 216 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0863 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    63 59 2 16 1 6 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0252 (by decide +kernel) )) scalar063_03)

theorem coefficient_0144_0015 :
    rowColumnCheck integerGrams directData pair0144 15 = true :=
  row_decoded_column integerGrams directData pair0144 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair0015 2 13 0 15 0 0 0 0 0 pair_query0144.permutations pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair0015 144 15 192 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    15 13 136 1 10 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 15 0 13 72 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 15 2 72 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0871 ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 0 2 136 1 23 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) )) scalar065_10)

theorem coefficient_0144_0080 :
    rowColumnCheck integerGrams directData pair0144 80 = true :=
  row_decoded_column integerGrams directData pair0144 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0080 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0144 pair0080 2 13 1 14 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0144.permutations
    pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData pair0144 pair0080 144 80 192 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0144 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 14 13 128 1 20 23 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0823 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 14 1 13 64 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0148 ordered_query0080 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 14 2 64 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 14 1 2 128 1 33 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0885 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1350 (by decide +kernel) )) scalar030_02)

theorem coefficient_0144_0144 :
    rowColumnCheck integerGrams directData pair0144 144 = true :=
  row_decoded_column integerGrams directData pair0144 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0144 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0144 pair0144 2 13 2 13 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0144.permutations
    pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData pair0144 pair0144 144 144 192 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0144
    pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 13 13 0 0 2 13 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0147 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 13 2 13 192 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0147 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 13 2 192 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0873 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13
    13 2 2 0 0 13 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0884 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0873 (by decide +kernel) )) scalar047_03)

theorem coefficient_0144_0207 :
    rowColumnCheck integerGrams directData pair0144 207 = true :=
  row_decoded_column integerGrams directData pair0144 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0144 pair0207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0144 pair0207 2 13 3 12 0 0 0 0 0 pair_query0144.permutations pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0144 pair0207 144 207 192 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0144 pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    12 13 8 1 20 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 12 3 13 200 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0146 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 12 2 200 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 3 2 8 1 13 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
