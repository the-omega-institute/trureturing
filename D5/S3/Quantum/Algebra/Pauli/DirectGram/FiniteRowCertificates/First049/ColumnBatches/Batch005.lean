/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch005.coefficient_2111_1876
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2111_1876 :
    rowColumnCheck integerGrams directData pair2111 1876 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1876
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair1876
      49 53 39 43 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2111.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair1876
        2111 1876 200 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 43 53
        16 1 22 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 39 53
        216 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 43 49
        216 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3590 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 39 49
        16 1 26 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3594 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2111_2111 :
    rowColumnCheck integerGrams directData pair2111 2111 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2111
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair2111
      49 53 49 53 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2111.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair2111
        2111 2111 200 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 53 53
        0 0 49 53 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 49 53
        200 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 53 49
        200 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 49 49
        0 0 53 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3600 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2111_2246 :
    rowColumnCheck integerGrams directData pair2111 2246 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2246
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair2246
      49 53 59 63 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2111.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair2246
        2111 2246 200 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 63 53
        1 1 22 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 59 53
        201 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3346 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 63 49
        201 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3610 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 59 49
        1 1 26 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3614 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2112_0018 :
    rowColumnCheck integerGrams directData pair2112 18 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0018
      49 54 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2112.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0018
        2112 18 138 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 18 54
        153 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 0 54
        19 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 18 49
        19 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 0 49
        153 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2112_0085 :
    rowColumnCheck integerGrams directData pair2112 85 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0085
      49 54 1 19 0
      0 0 0 0
      pair_query2112.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0085
        2112 85 138 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 19 54
        145 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 1 54
        27 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 19 49
        27 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 1 49
        145 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_0147 :
    rowColumnCheck integerGrams directData pair2112 147 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0147
      49 54 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2112.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0147
        2112 147 138 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 16 54
        17 1 12 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 2 54
        155 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3299 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 16 49
        155 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3620 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 2 49
        17 1 17 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0682 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2112_0212 :
    rowColumnCheck integerGrams directData pair2112 212 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0212
      49 54 3 17 0
      0 0 0 0
      pair_query2112.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0212
        2112 212 138 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 17 54
        25 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 3 54
        147 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 17 49
        147 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 3 49
        25 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_0401 :
    rowColumnCheck integerGrams directData pair2112 401 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0401
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0401
      49 54 6 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0401
        2112 401 138 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 20 54
        21 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 6 54
        159 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 20 49
        159 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3624 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 6 49
        21 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_0636 :
    rowColumnCheck integerGrams directData pair2112 636 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0636
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0636
      49 54 10 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0636
        2112 636 138 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 21 54
        85 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 21 10 54
        223 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3304 ordered_query0724
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 10 21 49
        223 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3628 ordered_query1456
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 10 49
        85 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_0855 :
    rowColumnCheck integerGrams directData pair2112 855 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0855
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0855
      49 54 14 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0855
        2112 855 138 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 22 54
        81 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 22 14 54
        219 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3305 ordered_query0992
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 14 22 49
        219 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3632 ordered_query1523
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 14 49
        81 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_1297 :
    rowColumnCheck integerGrams directData pair2112 1297 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1297
      49 54 23 32 0
      0 0 0 0
      pair_query2112.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1297
        2112 1297 138 2 6 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 32 54
        187 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 23 54
        49 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 32 49
        49 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 23 49
        187 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_1341 :
    rowColumnCheck integerGrams directData pair2112 1341 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1341
      49 54 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2112.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1341
        2112 1341 138 2 6 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 33 54
        179 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 24 54
        57 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 33 49
        57 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 24 49
        179 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2112_1380 :
    rowColumnCheck integerGrams directData pair2112 1380 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1380
      49 54 25 30 0
      0 0 0 0
      pair_query2112.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1380
        2112 1380 138 2 6 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 30 54
        51 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 25 54
        185 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 30 49
        185 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 25 49
        51 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_1422 :
    rowColumnCheck integerGrams directData pair2112 1422 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1422
      49 54 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2112.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1422
        2112 1422 138 2 6 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 31 54
        59 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3309 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 26 54
        177 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3314 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 31 49
        177 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 26 49
        59 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3649 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2112_1877 :
    rowColumnCheck integerGrams directData pair2112 1877 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1877
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1877
      49 54 39 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2112.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1877
        2112 1877 138 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 44 54
        16 1 22 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 39 54
        154 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3327 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 44 49
        154 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3657 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 39 49
        16 1 27 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1112 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2112_2112 :
    rowColumnCheck integerGrams directData pair2112 2112 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2112
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair2112
      49 54 49 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2112.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair2112
        2112 2112 138 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 54 54
        0 0 49 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 49 54
        138 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 54 49
        138 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 49 49
        0 0 54 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3667 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2112_2247 :
    rowColumnCheck integerGrams directData pair2112 2247 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2247
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair2247
      49 54 59 64 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2112.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair2247
        2112 2247 138 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 64 54
        1 1 22 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 59 54
        139 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3347 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 64 49
        139 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3677 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 59 49
        1 1 27 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1112 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2113_0025 :
    rowColumnCheck integerGrams directData pair2113 25 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0025
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0025
      49 55 0 25 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2113.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0025
        2113 25 170 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 25 55
        153 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 0 55
        51 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 25 49
        51 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 0 49
        153 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3710 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2113_0092 :
    rowColumnCheck integerGrams directData pair2113 92 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0092
      49 55 1 26 0
      0 0 0 0
      pair_query2113.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0092
        2113 92 170 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 26 55
        145 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 1 55
        59 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 26 49
        59 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 1 49
        145 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2113_0154 :
    rowColumnCheck integerGrams directData pair2113 154 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0154
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0154
      49 55 2 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2113.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0154
        2113 154 170 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 23 55
        17 1 12 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 2 55
        187 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3306 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 23 49
        187 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3687 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 2 49
        17 1 18 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0722 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
