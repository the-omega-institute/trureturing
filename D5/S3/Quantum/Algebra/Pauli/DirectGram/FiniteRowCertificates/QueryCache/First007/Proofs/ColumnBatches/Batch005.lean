/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch005.coefficient_0474_0288
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0474_0288 :
    rowColumnCheck integerGrams directData pair0474 288 = true :=
  row_decoded_column integerGrams directData pair0474 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0288 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0474 pair0288 7 33 4 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0474.permutations
    pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair0288 474 288 36 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 30 33 128 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0473 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    30 4 33 164 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0499 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 30 7 164 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2215
    ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 4 7 128 1 16 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0641
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0474_0351 :
    rowColumnCheck integerGrams directData pair0474 351 = true :=
  row_decoded_column integerGrams directData pair0474 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0351 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0474 pair0351 7 33 5 31 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0474.permutations
    pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair0351 474 351 36 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 31 33 136 1 31 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0474 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 31 5 33 172 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0500 ordered_query0368 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 31 7 172 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2216 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 31 5 7 136 1 36 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2242 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461 (by decide +kernel) )) scalar063_00)

theorem coefficient_0474_0413 :
    rowColumnCheck integerGrams directData pair0474 413 = true :=
  row_decoded_column integerGrams directData pair0474 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0413 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0474 pair0413 7 33 6 32 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0474.permutations
    pair_query0413.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair0413 474 413 36 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query0413 holo_map036 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 32 33 8 1 31 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0475 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    32 6 33 44 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0501 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 32 7 44 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2217
    ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 6 7 8 1 36 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2243 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1461
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0474_0474 :
    rowColumnCheck integerGrams directData pair0474 474 = true :=
  row_decoded_column integerGrams directData pair0474 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0474 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474
    pair0474 7 33 7 33 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0474.permutations pair_query0474.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0474 pair0474 474 474 36 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query0474 holo_map036 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 33 33 0 0 7 33 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 7 33 36 2 4 4 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 33 7 36 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2218
    ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 7 7 0 0 33 7 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2218 (by decide +kernel) )) scalar063_06)

theorem coefficient_0474_0536 :
    rowColumnCheck integerGrams directData pair0474 536 = true :=
  row_decoded_column integerGrams directData pair0474 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474 pair0536 7 33 8 36 0 0 0 0 0 pair_query0474.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0474 pair0536 474 536 36 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 36
    33 192 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 36 8 33 228 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0505 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 36 7 228 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2219 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 8 7 192 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2247 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0474_0761 :
    rowColumnCheck integerGrams directData pair0474 761 = true :=
  row_decoded_column integerGrams directData pair0474 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474 pair0761 7 33 12 35 0 0 0 0 0 pair_query0474.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0474 pair0761 474 761 36 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 35
    33 196 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 35 12 33 224 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0504 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 35 7 224 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2223 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 12 7 196 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0811 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0474_0963 :
    rowColumnCheck integerGrams directData pair0474 963 = true :=
  row_decoded_column integerGrams directData pair0474 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474 pair0963 7 33 16 27 0 0 0 0 0 pair_query0474.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0474 pair0963 474 963 36 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 27 33 134 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 27 16 33 162 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 27 7 162 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 16 7 134 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2238 ordered_query1079 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0474_1153 :
    rowColumnCheck integerGrams directData pair0474 1153 = true :=
  row_decoded_column integerGrams directData pair0474 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474 pair1153 7 33 20 23 0 0 0 0 0 pair_query0474.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0474 pair1153 474 1153 36 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 23 33 130 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 23 20 33 166 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 23 7 166 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2231 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 20 7 130 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2234 ordered_query1347 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0474_1205 :
    rowColumnCheck integerGrams directData pair0474 1205 = true :=
  row_decoded_column integerGrams directData pair0474 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair1205 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0474 pair1205 7 33 21 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0474.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair1205 474 1205 36 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 29 33 194 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0490 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    29 21 33 230 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0498 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 29 7 230 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2232 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    29 21 7 194 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2240 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_0474_1249 :
    rowColumnCheck integerGrams directData pair0474 1249 = true :=
  row_decoded_column integerGrams directData pair0474 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair1249 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0474
    pair1249 7 33 22 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0474.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0474 pair1249 474 1249 36 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0474 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 28 33 198 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0491 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 22 33 226 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0497 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 28 7 226 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2233 ordered_query1883
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 22 7 198 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2239 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0474_1932 :
    rowColumnCheck integerGrams directData pair0474 1932 = true :=
  row_decoded_column integerGrams directData pair0474 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair1932 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0474 pair1932 7 33 41 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0474.permutations
    pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair1932 474 1932 36 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 46 33 129 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    46 41 33 165 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0515 ordered_query2780 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 41 46 7 165 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2252
    ordered_query3089 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 46 41 7 129 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2257 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0474_2147 :
    rowColumnCheck integerGrams directData pair0474 2147 = true :=
  row_decoded_column integerGrams directData pair0474 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair2147 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0474 pair2147 7 33 51 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0474.permutations
    pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair2147 474 2147 36 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 56 33 145 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0520 ordered_query3785 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    56 51 33 181 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0525 ordered_query3450 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 51 56 7 181 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2262
    ordered_query3759 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 56 51 7 145 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2267 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0474_2262 :
    rowColumnCheck integerGrams directData pair0474 2262 = true :=
  row_decoded_column integerGrams directData pair0474 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair2262 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0474 pair2262 7 33 61 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0474.permutations
    pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair2262 474 2262 36 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 66 33 144 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0530 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 66 61 33 180 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0535 ordered_query4120 First066Data.first066_mixed_map180
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 61 66 7 180 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2272 ordered_query4429 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 66 61 7 144 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2277 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0475_0033 :
    rowColumnCheck integerGrams directData pair0475 33 = true :=
  row_decoded_column integerGrams directData pair0475 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0033 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0475 pair0033 7 34 0 33 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0475.permutations
    pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair0033 475 33 160 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 33 34 132 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    33 0 34 36 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0502 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 33 7 36 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 33 0 7 132 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2311 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0475_0098 :
    rowColumnCheck integerGrams directData pair0475 98 = true :=
  row_decoded_column integerGrams directData pair0475 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475 pair0098 7 34 1 32 0 0 0 0 0 pair_query0475.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0475 pair0098 475 98 160 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    32 34 140 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 32 1 34 44 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 32 7 44 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2279 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 1 7 140 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0475_0162 :
    rowColumnCheck integerGrams directData pair0475 162 = true :=
  row_decoded_column integerGrams directData pair0475 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475 pair0162 7 34 2 31 0 0 0 0 0 pair_query0475.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0475 pair0162 475 162 160 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    31 34 12 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 31 2 34 172 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0500 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 31 7 172 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 2 7 12 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0475_0225 :
    rowColumnCheck integerGrams directData pair0475 225 = true :=
  row_decoded_column integerGrams directData pair0475 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0225 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0475 pair0225 7 34 3 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0475.permutations
    pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair0225 475 225 160 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 30 34 4 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0472 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    30 3 34 164 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0499 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 30 7 164 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2281
    ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 3 7 4 1 16 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0643
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0475_0475 :
    rowColumnCheck integerGrams directData pair0475 475 = true :=
  row_decoded_column integerGrams directData pair0475 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0475 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475
    pair0475 7 34 7 34 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0475.permutations pair_query0475.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0475 pair0475 475 475 160 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query0475 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 34 34 0 0 7 34 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 7
    34 160 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0503 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 34 7 160 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2285 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 34 7 7 0 0 34 7 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0476 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2285 (by decide +kernel) )) scalar063_06)

theorem coefficient_0475_0706 :
    rowColumnCheck integerGrams directData pair0475 706 = true :=
  row_decoded_column integerGrams directData pair0475 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0706 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0475 pair0706 7 34 11 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0475.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair0706 475 706 160 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 35 34 64 1 33 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0480 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 35 11 34 224 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0504 ordered_query0771 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 35 7 224 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2289 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 35 11 7 64 1 36 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2313 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463 (by decide +kernel) )) scalar063_00)

theorem coefficient_0475_0921 :
    rowColumnCheck integerGrams directData pair0475 921 = true :=
  row_decoded_column integerGrams directData pair0475 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0921 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0475 pair0921 7 34 15 36 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0475.permutations
    pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair0921 475 921 160 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 36 34 68 1 23 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0484 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 36 15 34 228 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0505 ordered_query1039 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 36 7 228 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2293 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 36 15 7 68 1 26 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2314 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_0475_0962 :
    rowColumnCheck integerGrams directData pair0475 962 = true :=
  row_decoded_column integerGrams directData pair0475 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475 pair0962 7 34 16 26 0 0 0 0 0 pair_query0475.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0475 pair0962 475 962 160 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 26 34 134 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 26 16 34 38 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 26 7 38 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2294 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 16 7 134 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2304 ordered_query1079 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0475_1011 :
    rowColumnCheck integerGrams directData pair0475 1011 = true :=
  row_decoded_column integerGrams directData pair0475 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair1011 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0475 pair1011 7 34 17 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0475.permutations
    pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair1011 475 1011 160 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 25 34 142 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0486 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    25 17 34 46 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0494 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 25 7 46 3 17 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2295
    ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 17 7 142 3 17 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2303 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0475_1059 :
    rowColumnCheck integerGrams directData pair0475 1059 = true :=
  row_decoded_column integerGrams directData pair0475 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair1059 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475
    pair1059 7 34 18 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0475.permutations pair_query1059.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0475 pair1059 475 1059 160 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query1059 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 24 34 14 3 4 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0487 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 18 34 174 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0493 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 24 7 174 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2296 ordered_query1615
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 18 7 14 3 17 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2302 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_01)

theorem coefficient_0475_1106 :
    rowColumnCheck integerGrams directData pair0475 1106 = true :=
  row_decoded_column integerGrams directData pair0475 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0475 pair1106 7 34 19 23 0 0 0 0 0 pair_query0475.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0475 pair1106 475 1106 160 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0475 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 23 34 6 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 23 19 34 166 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 23 7 166 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2297 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 19 7 6 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query1280 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0475_1906 :
    rowColumnCheck integerGrams directData pair0475 1906 = true :=
  row_decoded_column integerGrams directData pair0475 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair1906 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0475 pair1906 7 34 40 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0475.permutations
    pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair1906 475 1906 160 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 46 34 5 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0509 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    46 40 34 165 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0515 ordered_query2714 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 40 46 7 165 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2318
    ordered_query3089 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 46 40 7 5 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2324 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0475_2131 :
    rowColumnCheck integerGrams directData pair0475 2131 = true :=
  row_decoded_column integerGrams directData pair0475 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair2131 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0475 pair2131 7 34 50 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0475.permutations
    pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair2131 475 2131 160 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 56 34 21 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0519 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    56 50 34 181 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0525 ordered_query3384 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 50 56 7 181 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2328
    ordered_query3759 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 56 50 7 21 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2334 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0475_2256 :
    rowColumnCheck integerGrams directData pair0475 2256 = true :=
  row_decoded_column integerGrams directData pair0475 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0475 pair2256 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0475 pair2256 7 34 60 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0475.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair0475 pair2256 475 2256 160 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0475
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 66 34 20 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0529 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 66 60 34 180 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0535 ordered_query4054 First066Data.first066_mixed_map180
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 60 66 7 180 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2338 ordered_query4429 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 66 60 7 20 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2344 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0476_0231 :
    rowColumnCheck integerGrams directData pair0476 231 = true :=
  row_decoded_column integerGrams directData pair0476 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476 pair0231 7 35 3 36 0 0 0 0 0 pair_query0476.permutations pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0476 pair0231 476 231 224 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    36 35 4 1 13 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 36 3 35 228 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0505 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 36 7 228 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2348 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 3 7 4 1 26 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_0476_0476 :
    rowColumnCheck integerGrams directData pair0476 476 = true :=
  row_decoded_column integerGrams directData pair0476 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0476 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476
    pair0476 7 35 7 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0476.permutations pair_query0476.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0476 pair0476 476 476 224 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0476 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 35 35 0 0 7 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0504 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 7
    35 224 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0504 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 35 7 224 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2352
    ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 7 7 0 0 35 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2352 (by decide +kernel) )) scalar056_13)

theorem coefficient_0476_0705 :
    rowColumnCheck integerGrams directData pair0476 705 = true :=
  row_decoded_column integerGrams directData pair0476 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0705 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476
    pair0705 7 35 11 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0476.permutations pair_query0705.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0476 pair0705 476 705 224 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0705
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 34 35 64 1 33 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0480 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    34 11 35 160 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0503 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 34 7 160 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2356 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 34 11 7 64 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) )) scalar036_01)

theorem coefficient_0476_0759 :
    rowColumnCheck integerGrams directData pair0476 759 = true :=
  row_decoded_column integerGrams directData pair0476 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476 pair0759 7 35 12 33 0 0 0 0 0 pair_query0476.permutations pair_query0759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0476 pair0759 476 759 224 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0759 holo_map224 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12
    33 35 196 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 12 35 36 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 33 7 36 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 12 7 196 2 13 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2378 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_0476_0812 :
    rowColumnCheck integerGrams directData pair0476 812 = true :=
  row_decoded_column integerGrams directData pair0476 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0812 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476
    pair0812 7 35 13 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0476.permutations pair_query0812.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0476 pair0812 476 812 224 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0812
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 32 35 204 2 23 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 13 35 44 3 4 6 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0501 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 32 7 44 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2358 ordered_query2151 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 13 7 204 2 13 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2377 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) )) scalar056_06)

theorem coefficient_0476_0864 :
    rowColumnCheck integerGrams directData pair0476 864 = true :=
  row_decoded_column integerGrams directData pair0476 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0864 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0476 pair0864 7 35 14 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0476.permutations
    pair_query0864.permutations (row_hnum_of_cached_queries integerGrams directData pair0476 pair0864 476 864 224 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0476
    pair_query0864 holo_map224 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 31 35 76 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    31 14 35 172 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0500 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 31 7 172 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2359
    ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 14 7 76 2 13 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2376 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0476_0915 :
    rowColumnCheck integerGrams directData pair0476 915 = true :=
  row_decoded_column integerGrams directData pair0476 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair0915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476 pair0915 7 35 15 30 0 0 0 0 0 pair_query0476.permutations pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0476 pair0915 476 915 224 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0476 pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15
    30 35 68 1 23 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 15 35 164 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 30 7 164 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2360 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 15 7 68 1 16 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0476_1112 :
    rowColumnCheck integerGrams directData pair0476 1112 = true :=
  row_decoded_column integerGrams directData pair0476 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair1112 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0476
    pair1112 7 35 19 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0476.permutations pair_query1112.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0476 pair1112 476 1112 224 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0476 pair_query1112
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 29 35 6 2 4 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0488 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 19 35 230 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0498 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 29 7 230 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2364 ordered_query1950
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 19 7 6 2 26 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) )) scalar056_06)

theorem coefficient_0476_1247 :
    rowColumnCheck integerGrams directData pair0476 1247 = true :=
  row_decoded_column integerGrams directData pair0476 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0476 pair1247 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0476 pair1247 7 35 22 26 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0476.permutations
    pair_query1247.permutations (row_hnum_of_cached_queries integerGrams directData pair0476 pair1247 476 1247 224 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0476
    pair_query1247 holo_map224 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 26 35 198 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0491 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    26 22 35 38 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0495 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 26 7 38 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2367
    ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 22 7 198 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2371 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0477_0230 :
    rowColumnCheck integerGrams directData pair0477 230 = true :=
  row_decoded_column integerGrams directData pair0477 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477 pair0230 7 36 3 35 0 0 0 0 0 pair_query0477.permutations pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0477 pair0230 477 230 228 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    35 36 4 1 13 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 35 3 36 224 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0504 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 35 7 224 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2415 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 3 7 4 1 36 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) )) scalar065_10)

theorem coefficient_0477_0477 :
    rowColumnCheck integerGrams directData pair0477 477 = true :=
  row_decoded_column integerGrams directData pair0477 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0477 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477
    pair0477 7 36 7 36 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0477.permutations pair_query0477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0477 pair0477 477 477 228 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0477 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 36 36 0 0 7 36 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 7
    36 228 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0505 ordered_query0505 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 36 7 228 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2419
    ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 7 7 0 0 36 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2419 (by decide +kernel) )) scalar056_13)

theorem coefficient_0477_0533 :
    rowColumnCheck integerGrams directData pair0477 533 = true :=
  row_decoded_column integerGrams directData pair0477 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477 pair0533 7 36 8 33 0 0 0 0 0 pair_query0477.permutations pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0477 pair0533 477 533 228 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8
    33 36 192 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 8 36 36 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 33 7 36 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 8 7 192 2 13 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2445 ordered_query0543 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0477_0590 :
    rowColumnCheck integerGrams directData pair0477 590 = true :=
  row_decoded_column integerGrams directData pair0477 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0590 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0477 pair0590 7 36 9 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0477.permutations
    pair_query0590.permutations (row_hnum_of_cached_queries integerGrams directData pair0477 pair0590 477 590 228 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0477
    pair_query0590 holo_map228 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 32 36 200 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    32 9 36 44 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0501 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 32 7 44 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2421
    ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 9 7 200 2 13 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2444 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0477_0646 :
    rowColumnCheck integerGrams directData pair0477 646 = true :=
  row_decoded_column integerGrams directData pair0477 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0646 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477
    pair0646 7 36 10 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0477.permutations pair_query0646.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0477 pair0646 477 646 228 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0646
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 31 36 72 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0479 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    31 10 36 172 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0500 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 31 7 172 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2422
    ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 10 7 72 2 13 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0477_0701 :
    rowColumnCheck integerGrams directData pair0477 701 = true :=
  row_decoded_column integerGrams directData pair0477 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0701 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477 pair0701 7 36 11 30 0 0 0 0 0 pair_query0477.permutations pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0477 pair0701 477 701 228 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11
    30 36 64 1 33 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 11 36 164 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 30 7 164 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2423 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 11 7 64 1 16 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0477_0919 :
    rowColumnCheck integerGrams directData pair0477 919 = true :=
  row_decoded_column integerGrams directData pair0477 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair0919 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477
    pair0919 7 36 15 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0477.permutations pair_query0919.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0477 pair0919 477 919 228 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0477 pair_query0919
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 34 36 68 1 23 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0484 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    34 15 36 160 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0503 ordered_query1041 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 15 34 7 160 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2427 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 34 15 7 68 1 36 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2446 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1473 (by decide +kernel) )) scalar036_01)

theorem coefficient_0477_1111 :
    rowColumnCheck integerGrams directData pair0477 1111 = true :=
  row_decoded_column integerGrams directData pair0477 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair1111 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0477 pair1111 7 36 19 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0477.permutations
    pair_query1111.permutations (row_hnum_of_cached_queries integerGrams directData pair0477 pair1111 477 1111 228 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0477
    pair_query1111 holo_map228 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 28 36 6 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0488 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    28 19 36 226 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0497 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 28 7 226 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2431 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    28 19 7 6 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2440 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) )) scalar056_02)

theorem coefficient_0477_1202 :
    rowColumnCheck integerGrams directData pair0477 1202 = true :=
  row_decoded_column integerGrams directData pair0477 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0477 pair1202 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0477
    pair1202 7 36 21 26 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0477.permutations pair_query1202.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0477 pair1202 477 1202 228 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0477 pair_query1202
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 26 36 194 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0490 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    26 21 36 38 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0495 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 26 7 38 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2433
    ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 21 7 194 3 17 12 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2438 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0478_0236 :
    rowColumnCheck integerGrams directData pair0478 236 = true :=
  row_decoded_column integerGrams directData pair0478 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0236 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478
    pair0236 7 37 3 41 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0478.permutations pair_query0236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0478 pair0236 478 236 133 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0236 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 41 37 4 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0472 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 3 37 129 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0510 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 3 41 7 129 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2482 ordered_query2754 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 3 7 4 1 7 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0283 (by decide +kernel) )) scalar036_02)

theorem coefficient_0478_0298 :
    rowColumnCheck integerGrams directData pair0478 298 = true :=
  row_decoded_column integerGrams directData pair0478 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0298 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478
    pair0298 7 37 4 40 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0478.permutations pair_query0298.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0478 pair0298 478 298 133 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0298 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 40 37 128 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0473 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 4 37 5 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0509 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 4 40 7 5 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 4 7 128 1 7 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0281 (by decide +kernel) )) scalar036_02)

theorem coefficient_0478_0359 :
    rowColumnCheck integerGrams directData pair0478 359 = true :=
  row_decoded_column integerGrams directData pair0478 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0359 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair0359 7 37 5 39 0 0 0 0 0 pair_query0478.permutations pair_query0359.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair0359 478 359 133 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0359 holo_map133 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5
    39 37 136 1 31 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 39 5 37 13 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0508 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 5 39 7 13 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 5 7 136 1 7 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0478_0419 :
    rowColumnCheck integerGrams directData pair0478 419 = true :=
  row_decoded_column integerGrams directData pair0478 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair0419 7 37 6 38 0 0 0 0 0 pair_query0478.permutations pair_query0419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair0419 478 419 133 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0419 holo_map133 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    38 37 8 1 31 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 38 6 37 141 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0507 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0074
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 38 7 141 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 6 7 8 1 7 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) )) scalar065_10)

theorem coefficient_0478_0478 :
    rowColumnCheck integerGrams directData pair0478 478 = true :=
  row_decoded_column integerGrams directData pair0478 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0478 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0478 pair0478 7 37 7 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0478.permutations
    pair_query0478.permutations (row_hnum_of_cached_queries integerGrams directData pair0478 pair0478 478 478 133 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0478
    pair_query0478 holo_map133 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 37 37 0 0 7 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0476 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0506 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 37 7 37 133 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0506 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 37 7 133 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2486 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 7 7 0 0 37 7 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2486 (by decide +kernel) )) scalar036_03)

theorem coefficient_0478_0714 :
    rowColumnCheck integerGrams directData pair0478 714 = true :=
  row_decoded_column integerGrams directData pair0478 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0714 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair0714 7 37 11 43 0 0 0 0 0 pair_query0478.permutations pair_query0714.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair0714 478 714 133 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0714 holo_map133 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 43
    37 64 1 33 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 43 11 37 197 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0512 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 11 43 7 197 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2490 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 11 7 64 1 7 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) )) scalar065_10)

theorem coefficient_0478_0927 :
    rowColumnCheck integerGrams directData pair0478 927 = true :=
  row_decoded_column integerGrams directData pair0478 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair0927 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair0927 7 37 15 42 0 0 0 0 0 pair_query0478.permutations pair_query0927.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair0927 478 927 133 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query0927 holo_map133 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 42
    37 68 1 23 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0937 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 42 15 37 193 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0511 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 42 7 193 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2494 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 15 7 68 1 7 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0478_2136 :
    rowColumnCheck integerGrams directData pair0478 2136 = true :=
  row_decoded_column integerGrams directData pair0478 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair2136 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair2136 7 37 50 61 0 0 0 0 0 pair_query0478.permutations pair_query2136.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair2136 478 2136 133 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query2136 holo_map133 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50
    61 37 21 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 61 50 37 144 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 50 61 7 144 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2529 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 50 7 21 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2540 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0478_2151 :
    rowColumnCheck integerGrams directData pair0478 2151 = true :=
  row_decoded_column integerGrams directData pair0478 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0478 pair2151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0478 pair2151 7 37 51 60 0 0 0 0 0 pair_query0478.permutations pair_query2151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0478 pair2151 478 2151 133 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0478 pair_query2151 holo_map133 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51
    60 37 145 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 51 37 20 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 60 7 20 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 60 51 7 145 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2539 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0479_0172 :
    rowColumnCheck integerGrams directData pair0479 172 = true :=
  row_decoded_column integerGrams directData pair0479 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479 pair0172 7 38 2 41 0 0 0 0 0 pair_query0479.permutations pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0479 pair0172 479 172 141 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    41 38 12 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 41 2 38 129 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query0172 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 2 41 7 129 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2548 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 2 7 12 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0479_0297 :
    rowColumnCheck integerGrams directData pair0479 297 = true :=
  row_decoded_column integerGrams directData pair0479 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479 pair0297 7 38 4 39 0 0 0 0 0 pair_query0479.permutations pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0479 pair0297 479 297 141 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4
    39 38 128 1 11 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 39 4 38 13 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0508 ordered_query0306 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 4 39 7 13 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2550 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 4 7 128 1 37 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_0479_0360 :
    rowColumnCheck integerGrams directData pair0479 360 = true :=
  row_decoded_column integerGrams directData pair0479 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0360 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479
    pair0360 7 38 5 40 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0479.permutations pair_query0360.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0479 pair0360 479 360 141 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0360
    holo_map141 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 40 38 136 1 31 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 5 38 5 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0509 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 40 7 5 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2551
    ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 5 7 136 1 27 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1101
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0479_0418 :
    rowColumnCheck integerGrams directData pair0479 418 = true :=
  row_decoded_column integerGrams directData pair0479 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479 pair0418 7 38 6 37 0 0 0 0 0 pair_query0479.permutations pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0479 pair0418 479 418 141 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    37 38 8 1 31 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 37 6 38 133 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query0440 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0039
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 37 7 133 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2552 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 6 7 8 1 17 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0479_0479 :
    rowColumnCheck integerGrams directData pair0479 479 = true :=
  row_decoded_column integerGrams directData pair0479 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0479 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479
    pair0479 7 38 7 38 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0479.permutations pair_query0479.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0479 pair0479 479 479 141 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0479 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 38 38 0 0 7 38 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0507 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 7
    38 141 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0507 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 38 7 141 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2553
    ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 7 7 0 0 38 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2553 (by decide +kernel) )) scalar056_13)

theorem coefficient_0479_0658 :
    rowColumnCheck integerGrams directData pair0479 658 = true :=
  row_decoded_column integerGrams directData pair0479 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0658 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479
    pair0658 7 38 10 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0479.permutations pair_query0658.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0479 pair0658 479 658 141 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0479 pair_query0658 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 43 38 72 2 27 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0479 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 10 38 197 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0512 ordered_query0708 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 10 43 7 197 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2556 ordered_query2888
    mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 10 7 72 2 5 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) )) scalar056_06)

theorem coefficient_0479_0875 :
    rowColumnCheck integerGrams directData pair0479 875 = true :=
  row_decoded_column integerGrams directData pair0479 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair0875 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0479 pair0875 7 38 14 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0479.permutations
    pair_query0875.permutations (row_hnum_of_cached_queries integerGrams directData pair0479 pair0875 479 875 141 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0479
    pair_query0875 holo_map141 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 42 38 76 2 23 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    42 14 38 193 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0511 ordered_query0976 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 42 7 193 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2560 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    42 14 7 76 2 5 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2588 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0166 (by decide +kernel) )) scalar056_02)

theorem coefficient_0479_2119 :
    rowColumnCheck integerGrams directData pair0479 2119 = true :=
  row_decoded_column integerGrams directData pair0479 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair2119 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0479 pair2119 7 38 49 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0479.permutations
    pair_query2119.permutations (row_hnum_of_cached_queries integerGrams directData pair0479 pair2119 479 2119 141 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0479
    pair_query2119 holo_map141 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 49 61 38 29 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0518 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 49 38 144 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0530 ordered_query3321 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 49 61 7 144 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2595 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 61 49 7 29 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2607 ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0479_2150 :
    rowColumnCheck integerGrams directData pair0479 2150 = true :=
  row_decoded_column integerGrams directData pair0479 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0479 pair2150 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0479
    pair2150 7 38 51 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0479.permutations pair_query2150.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0479 pair2150 479 2150 141 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0479 pair_query2150 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 59 38 145 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0520 ordered_query3991 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 51 38 28 3 4 15 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0528 ordered_query3455 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 59 7 28 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2597 ordered_query3960
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 59 51 7 145 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2605 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0480_0107 :
    rowColumnCheck integerGrams directData pair0480 107 = true :=
  row_decoded_column integerGrams directData pair0480 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0480 pair0107 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0480 pair0107 7 39 1 41 0 0 0 0 0 pair_query0480.permutations pair_query0107.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0480 pair0107 480 107 13 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0480 pair_query0107 holo_map013 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 41
    39 140 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 41 1 39 129 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query0106 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 1 41 7 129 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2614 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 1 7 140 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) )) scalar065_10)

theorem coefficient_0480_0296 :
    rowColumnCheck integerGrams directData pair0480 296 = true :=
  row_decoded_column integerGrams directData pair0480 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0480 pair0296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0480 pair0296 7 39 4 38 0 0 0 0 0 pair_query0480.permutations pair_query0296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0480 pair0296 480 296 13 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0480 pair_query0296 holo_map013 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 38
    39 128 1 11 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 38 4 39 141 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0507 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 38 7 141 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2617 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 4 7 128 1 27 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0480_0357 :
    rowColumnCheck integerGrams directData pair0480 357 = true :=
  row_decoded_column integerGrams directData pair0480 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0480 pair0357 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0480 pair0357 7 39 5 37 0 0 0 0 0 pair_query0480.permutations pair_query0357.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0480 pair0357 480 357 13 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0480 pair_query0357 holo_map013 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 37
    39 136 1 31 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 37 5 39 133 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query0374 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 37 7 133 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2618 ordered_query2486 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 5 7 136 1 17 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0480_0421 :
    rowColumnCheck integerGrams directData pair0480 421 = true :=
  row_decoded_column integerGrams directData pair0480 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0480 pair0421 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0480
    pair0421 7 39 6 40 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0480.permutations pair_query0421.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0480 pair0421 480 421 13 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0480 pair_query0421 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 40 39 8 1 31 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0475 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 6 39 5 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0509 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 40 7 5 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 6 7 8 1 27 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1101 (by decide +kernel) )) scalar036_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
