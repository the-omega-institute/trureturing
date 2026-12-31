/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch003.coefficient_0697_0028
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0697_0028 :
    rowColumnCheck integerGrams directData pair0697 28 = true :=
  row_decoded_column integerGrams directData pair0697 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0028 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0697 pair0028 11 26 0 28 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0697.permutations
    pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair0028 697 28 102 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 28 26 196 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    28 0 26 162 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0765 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 28 11 162 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1742
    ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 0 11 196 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1770 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0697_0287 :
    rowColumnCheck integerGrams directData pair0697 287 = true :=
  row_decoded_column integerGrams directData pair0697 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697 pair0287 11 26 4 29 0 0 0 0 0 pair_query0697.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0697 pair0287 697 287 102 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    4 29 26 192 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 29 4 26 166 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 29 11 166 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1746 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 4 11 192 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0279 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0697_0523 :
    rowColumnCheck integerGrams directData pair0697 523 = true :=
  row_decoded_column integerGrams directData pair0697 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0523 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0697 pair0523 11 26 8 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0697.permutations
    pair_query0523.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair0523 697 523 102 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query0523 holo_map102 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 23 26 128 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0745 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    23 8 26 230 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0760 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 23 11 230 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1750
    ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 8 11 128 1 15 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0602
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0697_0582 :
    rowColumnCheck integerGrams directData pair0697 582 = true :=
  row_decoded_column integerGrams directData pair0697 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0582 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0697 pair0582 11 26 9 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0697.permutations
    pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair0582 697 582 102 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 24 26 136 1 32 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0746 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 24 9 26 238 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0761 ordered_query0629 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 24 11 238 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1751 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 24 9 11 136 1 35 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1766 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1422 (by decide +kernel) )) scalar063_00)

theorem coefficient_0697_0640 :
    rowColumnCheck integerGrams directData pair0697 640 = true :=
  row_decoded_column integerGrams directData pair0697 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0640 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0697 pair0640 11 26 10 25 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0697.permutations
    pair_query0640.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair0640 697 640 102 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query0640 holo_map102 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 25 26 8 1 32 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0747 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    25 10 26 110 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0762 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 25 11 110 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1752
    ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 10 11 8 1 35 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1767 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1422
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0697_0697 :
    rowColumnCheck integerGrams directData pair0697 697 = true :=
  row_decoded_column integerGrams directData pair0697 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0697 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697
    pair0697 11 26 11 26 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0697.permutations pair_query0697.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0697 pair0697 697 697 102 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query0697 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 26 26 0 0 11 26 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26
    11 26 102 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 11 26 11 102 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1753
    ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 11 11 0 0 26 11 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1753 (by decide +kernel) )) scalar063_06)

theorem coefficient_0697_0753 :
    rowColumnCheck integerGrams directData pair0697 753 = true :=
  row_decoded_column integerGrams directData pair0697 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697 pair0753 11 26 12 27 0 0 0 0 0 pair_query0697.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0697 pair0753 697 753 102 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 27 26 132 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 27 12 26 226 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0764 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 27 11 226 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1754 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 12 11 132 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0815 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0697_0971 :
    rowColumnCheck integerGrams directData pair0697 971 = true :=
  row_decoded_column integerGrams directData pair0697 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697 pair0971 11 26 16 35 0 0 0 0 0 pair_query0697.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0697 pair0971 697 971 102 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    16 35 26 198 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 16 26 160 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 35 11 160 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 16 11 198 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1777 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0697_1166 :
    rowColumnCheck integerGrams directData pair0697 1166 = true :=
  row_decoded_column integerGrams directData pair0697 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair1166 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0697 pair1166 11 26 20 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0697.permutations
    pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair1166 697 1166 102 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20 36 26 194 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0757 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    36 20 26 164 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0773 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 36 11 164 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1762
    ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 20 11 194 3 14 13 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1778 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0697_1206 :
    rowColumnCheck integerGrams directData pair0697 1206 = true :=
  row_decoded_column integerGrams directData pair0697 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697 pair1206 11 26 21 30 0 0 0 0 0 pair_query0697.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0697 pair1206 697 1206 102 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 21 30 26 130 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 21 26 228 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 30 11 228 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1763 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 21 11 130 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772 ordered_query1418 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0697_1255 :
    rowColumnCheck integerGrams directData pair0697 1255 = true :=
  row_decoded_column integerGrams directData pair0697 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair1255 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0697
    pair1255 11 26 22 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0697.permutations pair_query1255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0697 pair1255 697 1255 102 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0697 pair_query1255 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 34 26 134 3 5 17 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0759 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 34 22 26 224 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0771 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 34 11 224 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1764 ordered_query2289
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 22 11 134 3 14 13 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1776 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_01)

theorem coefficient_0697_1956 :
    rowColumnCheck integerGrams directData pair0697 1956 = true :=
  row_decoded_column integerGrams directData pair0697 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair1956 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0697 pair1956 11 26 42 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0697.permutations
    pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair1956 697 1956 102 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 45 26 129 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0779 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    45 42 26 231 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0782 ordered_query2840 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 42 45 11 231 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1784
    ordered_query3026 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 42 11 129 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1787 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0697_2161 :
    rowColumnCheck integerGrams directData pair0697 2161 = true :=
  row_decoded_column integerGrams directData pair0697 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair2161 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0697 pair2161 11 26 52 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0697.permutations
    pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair2161 697 2161 102 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 55 26 145 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0789 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    55 52 26 247 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0792 ordered_query3510 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 52 55 11 247 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1794
    ordered_query3696 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 52 11 145 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1797 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0697_2266 :
    rowColumnCheck integerGrams directData pair0697 2266 = true :=
  row_decoded_column integerGrams directData pair0697 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0697 pair2266 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0697 pair2266 11 26 62 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0697.permutations
    pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData pair0697 pair2266 697 2266 102 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0697
    pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 65 26 144 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0799 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 65 62 26 246 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0802 ordered_query4180 mixed_map246 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 62 65 11 246 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1804 ordered_query4366 mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    65 62 11 144 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1807 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0698_0224 :
    rowColumnCheck integerGrams directData pair0698 224 = true :=
  row_decoded_column integerGrams directData pair0698 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698 pair0224 11 27 3 29 0 0 0 0 0 pair_query0698.permutations pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0698 pair0224 698 224 226 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3
    29 27 68 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 29 3 27 166 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 29 11 166 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1812 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 3 11 68 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0698_0469 :
    rowColumnCheck integerGrams directData pair0698 469 = true :=
  row_decoded_column integerGrams directData pair0698 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0469 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698
    pair0469 11 27 7 28 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0698.permutations pair_query0469.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0698 pair0469 698 469 226 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0469
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 28 27 64 1 23 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0744 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    28 7 27 162 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0765 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 28 11 162 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1816
    ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 7 11 64 1 35 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1837 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0698_0698 :
    rowColumnCheck integerGrams directData pair0698 698 = true :=
  row_decoded_column integerGrams directData pair0698 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0698 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698
    pair0698 11 27 11 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0698.permutations pair_query0698.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0698 pair0698 698 698 226 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0698 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 27 27 0 0 11 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27
    11 27 226 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0764 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 27 11 226 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1820
    ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 11 11 0 0 27 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1820 (by decide +kernel) )) scalar056_13)

theorem coefficient_0698_0752 :
    rowColumnCheck integerGrams directData pair0698 752 = true :=
  row_decoded_column integerGrams directData pair0698 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698 pair0752 11 27 12 26 0 0 0 0 0 pair_query0698.permutations pair_query0752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0698 pair0752 698 752 226 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0752 holo_map226 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 26 27 132 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 26 12 27 102 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 26 11 102 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query1753 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 12 11 132 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2
    ordered_query1835 ordered_query0815 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0698_0805 :
    rowColumnCheck integerGrams directData pair0698 805 = true :=
  row_decoded_column integerGrams directData pair0698 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0805 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0698 pair0805 11 27 13 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0698.permutations
    pair_query0805.permutations (row_hnum_of_cached_queries integerGrams directData pair0698 pair0805 698 805 226 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0698
    pair_query0805 holo_map226 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 25 27 140 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    25 13 27 110 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0762 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 25 11 110 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1822
    ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 13 11 140 2 12 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1834 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0698_0857 :
    rowColumnCheck integerGrams directData pair0698 857 = true :=
  row_decoded_column integerGrams directData pair0698 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0857 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698
    pair0857 11 27 14 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0698.permutations pair_query0857.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0698 pair0857 698 857 226 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0857
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 24 27 12 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0751 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 14 27 238 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0761 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 24 11 238 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1823 ordered_query1619
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 14 11 12 2 12 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) )) scalar056_06)

theorem coefficient_0698_0908 :
    rowColumnCheck integerGrams directData pair0698 908 = true :=
  row_decoded_column integerGrams directData pair0698 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair0908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698 pair0908 11 27 15 23 0 0 0 0 0 pair_query0698.permutations pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0698 pair0908 698 908 226 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0698 pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 23 27 4 1 23 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 23 15 27 230 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 23 11 230 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1824 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 15 11 4 1 15 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0698_1119 :
    rowColumnCheck integerGrams directData pair0698 1119 = true :=
  row_decoded_column integerGrams directData pair0698 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair1119 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0698
    pair1119 11 27 19 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0698.permutations pair_query1119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0698 pair1119 698 1119 226 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0698 pair_query1119
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 36 27 70 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0756 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    36 19 27 164 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0773 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 36 11 164 3 15 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1828
    ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 19 11 70 2 22 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1845 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0698_1254 :
    rowColumnCheck integerGrams directData pair0698 1254 = true :=
  row_decoded_column integerGrams directData pair0698 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0698 pair1254 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0698 pair1254 11 27 22 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0698.permutations
    pair_query1254.permutations (row_hnum_of_cached_queries integerGrams directData pair0698 pair1254 698 1254 226 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0698
    pair_query1254 holo_map226 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 33 27 134 3 5 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0759 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    33 22 27 100 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0770 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 33 11 100 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1831 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 33 22 11 134 3 15 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1842 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0699_0026 :
    rowColumnCheck integerGrams directData pair0699 26 = true :=
  row_decoded_column integerGrams directData pair0699 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0026 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0699 pair0026 11 28 0 26 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0699.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair0026 699 26 162 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 26 28 196 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    26 0 28 102 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0763 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 26 11 102 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1876
    ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 0 11 196 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1902 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0699_0091 :
    rowColumnCheck integerGrams directData pair0699 91 = true :=
  row_decoded_column integerGrams directData pair0699 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699 pair0091 11 28 1 25 0 0 0 0 0 pair_query0699.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0699 pair0091 699 91 162 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1
    25 28 204 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 25 1 28 110 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 25 11 110 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 1 11 204 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0699_0155 :
    rowColumnCheck integerGrams directData pair0699 155 = true :=
  row_decoded_column integerGrams directData pair0699 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699 pair0155 11 28 2 24 0 0 0 0 0 pair_query0699.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0699 pair0155 699 155 162 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    2 24 28 76 2 19 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 24 2 28 238 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0761 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 24 11 238 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 2 11 76 2 12 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0699_0218 :
    rowColumnCheck integerGrams directData pair0699 218 = true :=
  row_decoded_column integerGrams directData pair0699 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0699 pair0218 11 28 3 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0699.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair0218 699 218 162 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 23 28 68 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0740 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    23 3 28 230 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0760 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 23 11 230 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1879
    ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 3 11 68 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1899 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0699_0468 :
    rowColumnCheck integerGrams directData pair0699 468 = true :=
  row_decoded_column integerGrams directData pair0699 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0468 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0699 pair0468 11 28 7 27 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0699.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair0468 699 468 162 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 27 28 64 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0744 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 27 7 28 226 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0764 ordered_query0497 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 27 11 226 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1883 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 27 7 11 64 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1903 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_0699_0699 :
    rowColumnCheck integerGrams directData pair0699 699 = true :=
  row_decoded_column integerGrams directData pair0699 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0699 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699
    pair0699 11 28 11 28 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0699.permutations pair_query0699.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0699 pair0699 699 699 162 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query0699 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 28 28 0 0 11 28 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28
    11 28 162 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0765 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 28 11 162 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1887
    ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 11 11 0 0 28 11 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1887 (by decide +kernel) )) scalar063_06)

theorem coefficient_0699_0914 :
    rowColumnCheck integerGrams directData pair0699 914 = true :=
  row_decoded_column integerGrams directData pair0699 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0914 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0699 pair0914 11 28 15 29 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0699.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair0914 699 914 162 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 29 28 4 1 23 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0752 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    29 15 28 166 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0766 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 29 11 166 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1891
    ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 15 11 4 1 25 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1905 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0699_0969 :
    rowColumnCheck integerGrams directData pair0699 969 = true :=
  row_decoded_column integerGrams directData pair0699 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699 pair0969 11 28 16 33 0 0 0 0 0 pair_query0699.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0699 pair0969 699 969 162 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    16 33 28 198 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 16 28 100 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 33 11 100 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query2222
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 16 11 198 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1909 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0699_1018 :
    rowColumnCheck integerGrams directData pair0699 1018 = true :=
  row_decoded_column integerGrams directData pair0699 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair1018 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699
    pair1018 11 28 17 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0699.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0699 pair1018 699 1018 162 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 32 28 206 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0754 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 32 17 28 108 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0769 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 32 11 108 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1893 ordered_query2155
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 17 11 206 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1908 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0699_1066 :
    rowColumnCheck integerGrams directData pair0699 1066 = true :=
  row_decoded_column integerGrams directData pair0699 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair1066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0699 pair1066 11 28 18 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0699.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair1066 699 1066 162 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 31 28 78 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0755 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    31 18 28 236 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0768 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 31 11 236 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1894 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    31 18 11 78 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1907 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0699_1113 :
    rowColumnCheck integerGrams directData pair0699 1113 = true :=
  row_decoded_column integerGrams directData pair0699 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0699 pair1113 11 28 19 30 0 0 0 0 0 pair_query0699.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0699 pair1113 699 1113 162 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0699 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 19 30 28 70 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 19 28 228 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 30 11 228 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 19 11 70 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query1284 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0699_1905 :
    rowColumnCheck integerGrams directData pair0699 1905 = true :=
  row_decoded_column integerGrams directData pair0699 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair1905 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0699 pair1905 11 28 40 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0699.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair1905 699 1905 162 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 45 28 69 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0777 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    45 40 28 231 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0782 ordered_query2708 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 40 45 11 231 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1916
    ordered_query3026 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 40 11 69 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1921 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0699_2130 :
    rowColumnCheck integerGrams directData pair0699 2130 = true :=
  row_decoded_column integerGrams directData pair0699 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair2130 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0699 pair2130 11 28 50 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0699.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair2130 699 2130 162 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 55 28 85 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0787 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    55 50 28 247 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0792 ordered_query3378 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 50 55 11 247 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1926
    ordered_query3696 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 50 11 85 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1931 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0699_2255 :
    rowColumnCheck integerGrams directData pair0699 2255 = true :=
  row_decoded_column integerGrams directData pair0699 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0699 pair2255 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0699 pair2255 11 28 60 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0699.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair0699 pair2255 699 2255 162 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0699
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 65 28 84 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0797 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 65 60 28 246 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0802 ordered_query4048 mixed_map246 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 60 65 11 246 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1936 ordered_query4366 mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    65 60 11 84 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1941 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0700_0222 :
    rowColumnCheck integerGrams directData pair0700 222 = true :=
  row_decoded_column integerGrams directData pair0700 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700 pair0222 11 29 3 27 0 0 0 0 0 pair_query0700.permutations pair_query0222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0700 pair0222 700 222 166 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0222 holo_map166 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 27
    29 68 1 13 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 27 3 29 226 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0764 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 27 11 226 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 3 11 68 1 35 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0700_0284 :
    rowColumnCheck integerGrams directData pair0700 284 = true :=
  row_decoded_column integerGrams directData pair0700 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0284 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700 pair0284 11 29 4 26 0 0 0 0 0 pair_query0700.permutations pair_query0284.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0700 pair0284 700 284 166 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0284 holo_map166 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 26
    29 192 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 26 4 29 102 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 26 11 102 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 4 11 192 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0279
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0700_0345 :
    rowColumnCheck integerGrams directData pair0700 345 = true :=
  row_decoded_column integerGrams directData pair0700 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0345 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700
    pair0345 11 29 5 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0700.permutations pair_query0345.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0700 pair0345 700 345 166 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0345 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 25 29 200 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 5 29 110 3 4 5 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0762 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 25 11 110 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1948 ordered_query1686
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 5 11 200 2 12 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) )) scalar056_06)

theorem coefficient_0700_0405 :
    rowColumnCheck integerGrams directData pair0700 405 = true :=
  row_decoded_column integerGrams directData pair0700 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0405 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0700 pair0405 11 29 6 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0700.permutations
    pair_query0405.permutations (row_hnum_of_cached_queries integerGrams directData pair0700 pair0405 700 405 166 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0700
    pair_query0405 holo_map166 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 24 29 72 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    24 6 29 238 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0761 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 24 11 238 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1949 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    24 6 11 72 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1967 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0362 (by decide +kernel) )) scalar056_02)

theorem coefficient_0700_0464 :
    rowColumnCheck integerGrams directData pair0700 464 = true :=
  row_decoded_column integerGrams directData pair0700 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700 pair0464 11 29 7 23 0 0 0 0 0 pair_query0700.permutations pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0700 pair0464 700 464 166 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 23
    29 64 1 23 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 23 7 29 230 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 23 11 230 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1950 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 7 11 64 1 15 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0700_0700 :
    rowColumnCheck integerGrams directData pair0700 700 = true :=
  row_decoded_column integerGrams directData pair0700 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0700 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700
    pair0700 11 29 11 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0700.permutations pair_query0700.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0700 pair0700 700 700 166 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0700 holo_map166 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 29 29 0 0 11 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 11 29 166 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0766 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 29 11 166 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1954 ordered_query1954
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 11 11 0 0 29 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1954 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0700_0913 :
    rowColumnCheck integerGrams directData pair0700 913 = true :=
  row_decoded_column integerGrams directData pair0700 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair0913 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700
    pair0913 11 29 15 28 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0700.permutations pair_query0913.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0700 pair0913 700 913 166 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0700 pair_query0913 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 28 29 4 1 23 25 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0752 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 15 29 162 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0765 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 28 11 162 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1958 ordered_query1887
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 15 11 4 1 35 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1971 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433 (by decide +kernel) )) scalar036_01)

theorem coefficient_0700_1117 :
    rowColumnCheck integerGrams directData pair0700 1117 = true :=
  row_decoded_column integerGrams directData pair0700 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair1117 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0700 pair1117 11 29 19 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0700.permutations
    pair_query1117.permutations (row_hnum_of_cached_queries integerGrams directData pair0700 pair1117 700 1117 166 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0700
    pair_query1117 holo_map166 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 34 29 70 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0756 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    34 19 29 224 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0771 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 34 11 224 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1962 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    34 19 11 70 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1977 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0657 (by decide +kernel) )) scalar056_02)

theorem coefficient_0700_1163 :
    rowColumnCheck integerGrams directData pair0700 1163 = true :=
  row_decoded_column integerGrams directData pair0700 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0700 pair1163 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0700
    pair1163 11 29 20 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0700.permutations pair_query1163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0700 pair1163 700 1163 166 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0700 pair_query1163 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20 33 29 194 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0757 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 20 29 100 2 4 26 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 33 11 100 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1963
    ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 20 11 194 3 15 13
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1976 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0701_0230 :
    rowColumnCheck integerGrams directData pair0701 230 = true :=
  row_decoded_column integerGrams directData pair0701 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0230 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701
    pair0230 11 30 3 35 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0701.permutations pair_query0230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0701 pair0230 701 230 228 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0230 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 35 30 68 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0740 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 3 30 160 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0772 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 35 11 160 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2013
    ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 3 11 68 1 6 3 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0701_0477 :
    rowColumnCheck integerGrams directData pair0701 477 = true :=
  row_decoded_column integerGrams directData pair0701 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair0477 11 30 7 36 0 0 0 0 0 pair_query0701.permutations pair_query0477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair0477 701 477 228 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0477 holo_map228 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7
    36 30 64 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 36 7 30 164 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0773 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 36 11 164 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 7 11 64 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0701_0533 :
    rowColumnCheck integerGrams directData pair0701 533 = true :=
  row_decoded_column integerGrams directData pair0701 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0533 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701
    pair0533 11 30 8 33 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0701.permutations pair_query0533.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0701 pair0533 701 533 228 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0533 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 33 30 128 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0745 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 8 30 100 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0770 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 33 11 100 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2018
    ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 8 11 128 1 6 2 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0242
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0701_0590 :
    rowColumnCheck integerGrams directData pair0701 590 = true :=
  row_decoded_column integerGrams directData pair0701 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair0590 11 30 9 32 0 0 0 0 0 pair_query0701.permutations pair_query0590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair0590 701 590 228 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0590 holo_map228 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9
    32 30 136 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 32 9 30 108 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0769 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 32 11 108 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 9 11 136 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0701_0646 :
    rowColumnCheck integerGrams directData pair0701 646 = true :=
  row_decoded_column integerGrams directData pair0701 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0646 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair0646 11 30 10 31 0 0 0 0 0 pair_query0701.permutations pair_query0646.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair0646 701 646 228 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0646 holo_map228 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 31 30 8 1 32 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 31 10 30 236 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0768 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 31 11 236 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 10 11 8 1 6 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0701_0701 :
    rowColumnCheck integerGrams directData pair0701 701 = true :=
  row_decoded_column integerGrams directData pair0701 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0701 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0701 pair0701 11 30 11 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0701.permutations
    pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData pair0701 pair0701 701 701 228 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0701
    pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 30 30 0 0 11 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0748 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0767 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 30 11 30 228 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0767 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 30 11 228 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2021 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 11 11 0 0 30 11 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2021 (by decide +kernel) )) scalar036_03)

theorem coefficient_0701_0919 :
    rowColumnCheck integerGrams directData pair0701 919 = true :=
  row_decoded_column integerGrams directData pair0701 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair0919 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair0919 11 30 15 34 0 0 0 0 0 pair_query0701.permutations pair_query0919.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair0919 701 919 228 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query0919 holo_map228 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 34 30 4 1 23 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 34 15 30 224 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0771 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 34 11 224 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 15 11 4 1 6 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0701_1111 :
    rowColumnCheck integerGrams directData pair0701 1111 = true :=
  row_decoded_column integerGrams directData pair0701 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair1111 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair1111 11 30 19 28 0 0 0 0 0 pair_query0701.permutations pair_query1111.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair1111 701 1111 228 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query1111 holo_map228 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    19 28 30 70 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 28 19 30 162 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 28 11 162 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query1887 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 19 11 70 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038
    ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0701_1202 :
    rowColumnCheck integerGrams directData pair0701 1202 = true :=
  row_decoded_column integerGrams directData pair0701 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0701 pair1202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0701 pair1202 11 30 21 26 0 0 0 0 0 pair_query0701.permutations pair_query1202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0701 pair1202 701 1202 228 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0701 pair_query1202 holo_map228 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    21 26 30 130 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 26 21 30 102 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 26 11 102 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query1753 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 21 11 130 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2
    ordered_query2036 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0702_0166 :
    rowColumnCheck integerGrams directData pair0702 166 = true :=
  row_decoded_column integerGrams directData pair0702 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702 pair0166 11 31 2 35 0 0 0 0 0 pair_query0702.permutations pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0702 pair0166 702 166 236 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2
    35 31 76 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 2 31 160 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 35 11 160 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 2 11 76 2 4 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2112 ordered_query0145 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0702_0417 :
    rowColumnCheck integerGrams directData pair0702 417 = true :=
  row_decoded_column integerGrams directData pair0702 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0417 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0702 pair0417 11 31 6 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0702.permutations
    pair_query0417.permutations (row_hnum_of_cached_queries integerGrams directData pair0702 pair0417 702 417 236 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0702
    pair_query0417 holo_map236 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 36 31 72 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    36 6 31 164 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0773 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 36 11 164 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2083
    ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 6 11 72 2 4 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2113 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0702_0532 :
    rowColumnCheck integerGrams directData pair0702 532 = true :=
  row_decoded_column integerGrams directData pair0702 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702 pair0532 11 31 8 32 0 0 0 0 0 pair_query0702.permutations pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0702 pair0532 702 532 236 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8
    32 31 128 1 12 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 32 8 31 108 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0769 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 32 11 108 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 8 11 128 1 36 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) )) scalar065_10)

theorem coefficient_0702_0591 :
    rowColumnCheck integerGrams directData pair0702 591 = true :=
  row_decoded_column integerGrams directData pair0702 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0591 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702
    pair0591 11 31 9 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0702.permutations pair_query0591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0702 pair0591 702 591 236 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0591
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 33 31 136 1 32 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0746 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    33 9 31 100 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0770 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 33 11 100 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 33 9 11 136 1 26 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1062 (by decide +kernel) )) scalar036_01)

theorem coefficient_0702_0645 :
    rowColumnCheck integerGrams directData pair0702 645 = true :=
  row_decoded_column integerGrams directData pair0702 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702 pair0645 11 31 10 30 0 0 0 0 0 pair_query0702.permutations pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0702 pair0645 702 645 236 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 30 31 8 1 32 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 10 31 228 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 30 11 228 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2087 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 10 11 8 1 16 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0702_0702 :
    rowColumnCheck integerGrams directData pair0702 702 = true :=
  row_decoded_column integerGrams directData pair0702 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0702 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702
    pair0702 11 31 11 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0702.permutations pair_query0702.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0702 pair0702 702 702 236 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0702 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 31 31 0 0 11 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31
    11 31 236 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0768 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 31 11 236 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2088
    ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 11 11 0 0 31 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2088 (by decide +kernel) )) scalar056_13)

theorem coefficient_0702_0867 :
    rowColumnCheck integerGrams directData pair0702 867 = true :=
  row_decoded_column integerGrams directData pair0702 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair0867 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702
    pair0867 11 31 14 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0702.permutations pair_query0867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0702 pair0867 702 867 236 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0702 pair_query0867
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 34 31 12 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0751 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    34 14 31 224 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0771 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 34 11 224 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2091
    ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 14 11 12 2 4 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0702_1063 :
    rowColumnCheck integerGrams directData pair0702 1063 = true :=
  row_decoded_column integerGrams directData pair0702 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair1063 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0702 pair1063 11 31 18 28 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0702.permutations
    pair_query1063.permutations (row_hnum_of_cached_queries integerGrams directData pair0702 pair1063 702 1063 236 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0702
    pair_query1063 holo_map236 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 28 31 78 3 4 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0755 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    28 18 31 162 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0765 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 28 11 162 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2095
    ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 18 11 78 3 16 9 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2105 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0702_1201 :
    rowColumnCheck integerGrams directData pair0702 1201 = true :=
  row_decoded_column integerGrams directData pair0702 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0702 pair1201 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0702
    pair1201 11 31 21 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0702.permutations pair_query1201.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0702 pair1201 702 1201 236 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0702 pair_query1201
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 25 31 130 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0758 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    25 21 31 110 3 4 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0762 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 25 11 110 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2098
    ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 21 11 130 2 27 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2102 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0703_0101 :
    rowColumnCheck integerGrams directData pair0703 101 = true :=
  row_decoded_column integerGrams directData pair0703 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0703 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0703 pair0101 11 32 1 35 0 0 0 0 0 pair_query0703.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0703 pair0101 703 101 108 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0703 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 35
    32 204 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 1 32 160 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 35 11 160 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 1 11 204 2 4 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2179 ordered_query0078 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0703_0356 :
    rowColumnCheck integerGrams directData pair0703 356 = true :=
  row_decoded_column integerGrams directData pair0703 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0703 pair0356 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0703
    pair0356 11 32 5 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0703.permutations pair_query0356.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0703 pair0356 703 356 108 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0703 pair_query0356 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 36 32 200 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 5 32 164 3 5 4 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0773 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 36 11 164 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2149 ordered_query2423
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 5 11 200 2 4 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) )) scalar056_06)

theorem coefficient_0703_0531 :
    rowColumnCheck integerGrams directData pair0703 531 = true :=
  row_decoded_column integerGrams directData pair0703 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0703 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0703 pair0531 11 32 8 31 0 0 0 0 0 pair_query0703.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0703 pair0531 703 531 108 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0703 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 31
    32 128 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 31 8 32 236 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0768 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 31 11 236 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2152 ordered_query2088 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 8 11 128 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_0703_0588 :
    rowColumnCheck integerGrams directData pair0703 588 = true :=
  row_decoded_column integerGrams directData pair0703 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0703 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0703 pair0588 11 32 9 30 0 0 0 0 0 pair_query0703.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0703 pair0588 703 588 108 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0703 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 30
    32 136 1 32 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 9 32 228 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 30 11 228 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2153 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 9 11 136 1 16 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0614
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0703_0648 :
    rowColumnCheck integerGrams directData pair0703 648 = true :=
  row_decoded_column integerGrams directData pair0703 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0703 pair0648 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0703
    pair0648 11 32 10 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0703.permutations pair_query0648.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0703 pair0648 703 648 108 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0703 pair_query0648 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 33 32 8 1 32 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0747 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 10 32 100 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0770 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 33 11 100 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2154
    ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 10 11 8 1 26 22 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1062
    (by decide +kernel) )) scalar036_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
