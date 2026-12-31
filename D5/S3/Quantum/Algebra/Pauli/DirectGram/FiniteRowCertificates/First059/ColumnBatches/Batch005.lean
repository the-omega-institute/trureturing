/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch005.coefficient_2246_2111
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2246_2111 :
    rowColumnCheck integerGrams directData pair2246 2111 = true := by
  apply row_decoded_column integerGrams directData pair2246 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2246 pair2111
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2246 pair2111
      59 63 49 53 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2246.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2246 pair2111
        2246 2111 200 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2246 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 53 63
        1 1 32 26 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 49 63
        201 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4006 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 53 59
        201 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4270 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 49 59
        1 1 36 22 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1462 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2246_2246 :
    rowColumnCheck integerGrams directData pair2246 2246 = true := by
  apply row_decoded_column integerGrams directData pair2246 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2246 pair2246
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2246 pair2246
      59 63 59 63 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2246.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2246 pair2246
        2246 2246 200 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2246 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 63 63
        0 0 59 63 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 59 63
        200 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 63 59
        200 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 59 59
        0 0 63 59 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4280 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2247_0018 :
    rowColumnCheck integerGrams directData pair2247 18 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0018
      59 64 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2247.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0018
        2247 18 138 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 18 64
        152 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 0 64
        18 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3971 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 18 59
        18 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4288 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 0 59
        152 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4306 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2247_0085 :
    rowColumnCheck integerGrams directData pair2247 85 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0085
      59 64 1 19 0
      0 0 0 0
      pair_query2247.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0085
        2247 85 138 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 19 64
        144 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 1 64
        26 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 19 59
        26 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4289 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 1 59
        144 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2247_0147 :
    rowColumnCheck integerGrams directData pair2247 147 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0147
      59 64 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2247.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0147
        2247 147 138 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 16 64
        16 1 12 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 2 64
        154 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3969 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 16 59
        154 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4290 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 2 59
        16 1 17 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0682 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2247_0212 :
    rowColumnCheck integerGrams directData pair2247 212 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0212
      59 64 3 17 0
      0 0 0 0
      pair_query2247.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0212
        2247 212 138 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 17 64
        24 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 3 64
        146 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 17 59
        146 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 3 59
        24 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2247_0401 :
    rowColumnCheck integerGrams directData pair2247 401 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0401
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0401
      59 64 6 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2247.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0401
        2247 401 138 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 20 64
        20 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3959 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 20 6 64
        158 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3973 ordered_query0466
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 6 20 59
        158 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4294 ordered_query1399
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 6 59
        20 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4308 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2247_0636 :
    rowColumnCheck integerGrams directData pair2247 636 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0636
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0636
      59 64 10 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2247.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0636
        2247 636 138 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 21 64
        84 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3963 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 21 10 64
        222 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3974 ordered_query0734
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 10 21 59
        222 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4298 ordered_query1466
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 10 59
        84 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4309 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2247_0855 :
    rowColumnCheck integerGrams directData pair2247 855 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair0855
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair0855
      59 64 14 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2247.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair0855
        2247 855 138 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 22 64
        80 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3967 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 22 14 64
        218 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3975 ordered_query1002
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 14 22 59
        218 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4302 ordered_query1533
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 14 59
        80 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4310 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2247_1297 :
    rowColumnCheck integerGrams directData pair2247 1297 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair1297
      59 64 23 32 0
      0 0 0 0
      pair_query2247.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair1297
        2247 1297 138 2 7 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 32 64
        186 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 23 64
        48 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 32 59
        48 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 23 59
        186 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2247_1341 :
    rowColumnCheck integerGrams directData pair2247 1341 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair1341
      59 64 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2247.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair1341
        2247 1341 138 2 7 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 33 64
        178 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 33 24 64
        56 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3986 ordered_query1672
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 24 33 59
        56 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4312 ordered_query2270
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 24 59
        178 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2247_1380 :
    rowColumnCheck integerGrams directData pair2247 1380 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair1380
      59 64 25 30 0
      0 0 0 0
      pair_query2247.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair1380
        2247 1380 138 2 7 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 30 64
        50 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 25 64
        184 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3983 ordered_query1739
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 25 30 59
        184 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4313 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 25 59
        50 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2247_1422 :
    rowColumnCheck integerGrams directData pair2247 1422 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair1422
      59 64 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2247.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair1422
        2247 1422 138 2 7 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 31 64
        58 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3979 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 26 64
        176 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3984 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 31 59
        176 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4314 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 26 59
        58 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4319 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2247_1877 :
    rowColumnCheck integerGrams directData pair2247 1877 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair1877
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair1877
      59 64 39 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2247.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair1877
        2247 1877 138 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 44 64
        17 1 32 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 39 64
        155 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3997 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 44 59
        155 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4327 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 39 59
        17 1 37 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1502 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2247_2112 :
    rowColumnCheck integerGrams directData pair2247 2112 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair2112
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair2112
      59 64 49 54 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2247.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair2112
        2247 2112 138 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 54 64
        1 1 32 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 49 64
        139 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4007 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 54 59
        139 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4337 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 49 59
        1 1 37 22 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1502 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2247_2247 :
    rowColumnCheck integerGrams directData pair2247 2247 = true := by
  apply row_decoded_column integerGrams directData pair2247 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2247 pair2247
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2247 pair2247
      59 64 59 64 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2247.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2247 pair2247
        2247 2247 138 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2247 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 64 64
        0 0 59 64 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 59 64
        138 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 64 59
        138 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 59 59
        0 0 64 59 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4347 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2248_0025 :
    rowColumnCheck integerGrams directData pair2248 25 = true := by
  apply row_decoded_column integerGrams directData pair2248 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2248 pair0025
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2248 pair0025
      59 65 0 25 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2248.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2248 pair0025
        2248 25 170 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2248 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 25 65
        152 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 0 65
        50 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3978 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 25 59
        50 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 0 59
        152 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2248_0092 :
    rowColumnCheck integerGrams directData pair2248 92 = true := by
  apply row_decoded_column integerGrams directData pair2248 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2248 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2248 pair0092
      59 65 1 26 0
      0 0 0 0
      pair_query2248.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2248 pair0092
        2248 92 170 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2248 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 26 65
        144 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 1 65
        58 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 26 59
        58 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 1 59
        144 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2248_0154 :
    rowColumnCheck integerGrams directData pair2248 154 = true := by
  apply row_decoded_column integerGrams directData pair2248 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2248 pair0154
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2248 pair0154
      59 65 2 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2248.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2248 pair0154
        2248 154 170 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2248 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 23 65
        16 1 12 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 2 65
        186 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3976 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 23 59
        186 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4357 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 2 59
        16 1 18 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0722 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2248_0219 :
    rowColumnCheck integerGrams directData pair2248 219 = true := by
  apply row_decoded_column integerGrams directData pair2248 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2248 pair0219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2248 pair0219
      59 65 3 24 0
      0 0 0 0
      pair_query2248.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2248 pair0219
        2248 219 170 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2248 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 24 65
        24 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 3 65
        178 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 24 59
        178 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 3 59
        24 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
