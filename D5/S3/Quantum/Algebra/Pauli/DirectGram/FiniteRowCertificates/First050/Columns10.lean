/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Columns10
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2129_1904 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Columns10.coefficient_2129_1904
   digest: Exact coefficient_2129_1904 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2129_1904 :
    rowColumnCheck integerGrams directData pair2129 1904 = true := by
  apply row_decoded_column integerGrams directData pair2129 pair1904
    1904 pair_query1904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair1904
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2129 pair1904
      50 54 40 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2129.permutations pair_query1904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2129 pair1904
        2129 1904 130 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2129 pair_query1904
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 44 54
        16 1 23 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 40 54
        146 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3394 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 44 50
        146 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3658 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 40 50
        16 1 27 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1113 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2129_2129 :
    rowColumnCheck integerGrams directData pair2129 2129 = true := by
  apply row_decoded_column integerGrams directData pair2129 pair2129
    2129 pair_query2129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair2129
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2129 pair2129
      50 54 50 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2129.permutations pair_query2129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2129 pair2129
        2129 2129 130 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2129 pair_query2129
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 54 54
        0 0 50 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 50 54
        130 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 54 50
        130 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 50 50
        0 0 54 50 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3668 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2129_2254 :
    rowColumnCheck integerGrams directData pair2129 2254 = true := by
  apply row_decoded_column integerGrams directData pair2129 pair2254
    2254 pair_query2254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2129 pair2254
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2129 pair2254
      50 54 60 64 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2129.permutations pair_query2254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2129 pair2254
        2129 2254 130 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2129 pair_query2254
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 64 54
        1 1 23 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3410 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 60 54
        131 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3414 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 64 50
        131 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3678 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 60 50
        1 1 27 33 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1113 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2130_0026 :
    rowColumnCheck integerGrams directData pair2130 26 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0026
    26 pair_query0026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0026
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0026
      50 55 0 26 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2130.permutations pair_query0026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0026
        2130 26 162 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0026
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 26 55
        145 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3350 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 0 55
        51 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3376 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 26 50
        51 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 0 50
        145 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3711 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2130_0091 :
    rowColumnCheck integerGrams directData pair2130 91 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0091
    91 pair_query0091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0091
      50 55 1 25 0
      0 0 0 0
      pair_query2130.permutations pair_query0091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0091
        2130 91 162 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0091
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 25 55
        153 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 1 55
        59 3 10 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3375 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 25 50
        59 3 11 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 1 50
        153 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2130_0155 :
    rowColumnCheck integerGrams directData pair2130 155 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0155
    155 pair_query0155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0155
      50 55 2 24 0
      0 0 0 0
      pair_query2130.permutations pair_query0155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0155
        2130 155 162 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0155
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 24 55
        25 2 19 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 2 55
        187 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 24 50
        187 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 2 50
        25 2 15 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2130_0218 :
    rowColumnCheck integerGrams directData pair2130 218 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0218
    218 pair_query0218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0218
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0218
      50 55 3 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2130.permutations pair_query0218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0218
        2130 218 162 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0218
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 23 55
        17 1 13 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 3 55
        179 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3373 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 23 50
        179 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3688 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 3 50
        17 1 18 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0723 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2130_0468 :
    rowColumnCheck integerGrams directData pair2130 468 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0468
    468 pair_query0468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0468
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0468
      50 55 7 27 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2130.permutations pair_query0468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0468
        2130 468 162 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0468
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 27 55
        21 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3357 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 27 7 55
        183 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3377 ordered_query0524
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 7 27 50
        183 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3692 ordered_query1859
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 7 50
        21 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2130_0699 :
    rowColumnCheck integerGrams directData pair2130 699 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0699
    699 pair_query0699.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0699
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0699
      50 55 11 28 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2130.permutations pair_query0699.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0699
        2130 699 162 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0699
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 28 55
        85 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3361 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 28 11 55
        247 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3378 ordered_query0792
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 11 28 50
        247 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3696 ordered_query1926
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 11 50
        85 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3713 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2130_0914 :
    rowColumnCheck integerGrams directData pair2130 914 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0914
    914 pair_query0914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0914
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0914
      50 55 15 29 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2130.permutations pair_query0914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0914
        2130 914 162 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0914
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 29 55
        81 2 13 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3365 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 29 15 55
        243 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3379 ordered_query1060
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 15 29 50
        243 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3700 ordered_query1993
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 15 50
        81 2 15 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3714 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0424 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2130_0969 :
    rowColumnCheck integerGrams directData pair2130 969 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair0969
    969 pair_query0969.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair0969
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair0969
      50 55 16 33 0
      0 0 0 0
      pair_query2130.permutations pair_query0969.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair0969
        2130 969 162 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query0969
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 33 55
        147 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 16 55
        49 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3383 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 33 50
        49 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 16 50
        147 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3718 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2130_1018 :
    rowColumnCheck integerGrams directData pair2130 1018 = true := by
  apply row_decoded_column integerGrams directData pair2130 pair1018
    1018 pair_query1018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2130 pair1018
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2130 pair1018
      50 55 17 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2130.permutations pair_query1018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2130 pair1018
        2130 1018 162 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2130 pair_query1018
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 32 55
        155 3 10 6 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 32 17 55
        57 3 10 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3382 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 32 50
        57 3 12 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3702 ordered_query2194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 17 50
        155 3 12 3 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
