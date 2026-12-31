/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/Columns08
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2265_1500 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/Columns08.coefficient_2265_1500
   digest: Exact coefficient_2265_1500 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2265_1500 :
    rowColumnCheck integerGrams directData pair2265 1500 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1500
    1500 pair_query1500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1500
      62 64 28 30 0
      0 0 0 0
      pair_query2265.permutations pair_query1500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1500
        2265 1500 70 2 7 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1500
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 30 64
        50 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 28 64
        116 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query1940
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 28 30 62
        116 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4316 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 28 62
        50 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2265_1542 :
    rowColumnCheck integerGrams directData pair2265 1542 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1542
    1542 pair_query1542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1542
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1542
      62 64 29 34 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2265.permutations pair_query1542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1542
        2265 1542 70 2 7 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1542
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 34 64
        54 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4183 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 29 64
        112 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2007
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 29 34 62
        112 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4317 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 29 62
        54 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4322 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2265_1955 :
    rowColumnCheck integerGrams directData pair2265 1955 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1955
    1955 pair_query1955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1955
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1955
      62 64 42 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2265.permutations pair_query1955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1955
        2265 1955 70 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1955
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 44 64
        17 1 35 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 42 64
        87 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4198 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 44 62
        87 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4330 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 42 62
        17 1 37 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2265_2160 :
    rowColumnCheck integerGrams directData pair2265 2160 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair2160
    2160 pair_query2160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair2160
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair2160
      62 64 52 54 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2265.permutations pair_query2160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair2160
        2265 2160 70 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query2160
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 54 64
        1 1 35 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 52 64
        71 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4208 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 54 62
        71 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4340 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 52 62
        1 1 37 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2265_2265 :
    rowColumnCheck integerGrams directData pair2265 2265 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair2265
    2265 pair_query2265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair2265
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair2265
      62 64 62 64 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2265.permutations pair_query2265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair2265
        2265 2265 70 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query2265
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 64 64
        0 0 62 64 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 62 64
        70 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 64 62
        70 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 62 62
        0 0 64 62 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4350 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2266_0028 :
    rowColumnCheck integerGrams directData pair2266 28 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0028
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0028
      62 65 0 28 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2266.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0028
        2266 28 102 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 28 65
        84 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 0 65
        50 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 28 62
        50 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 0 62
        84 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4383 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2266_0287 :
    rowColumnCheck integerGrams directData pair2266 287 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0287
      62 65 4 29 0
      0 0 0 0
      pair_query2266.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0287
        2266 287 102 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 29 65
        80 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 4 65
        54 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 29 62
        54 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 4 62
        80 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2266_0523 :
    rowColumnCheck integerGrams directData pair2266 523 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0523
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0523
      62 65 8 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2266.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0523
        2266 523 102 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 23 65
        16 1 15 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 8 65
        118 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4177 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 23 62
        118 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4363 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 8 62
        16 1 18 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0725 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2266_0582 :
    rowColumnCheck integerGrams directData pair2266 582 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0582
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0582
      62 65 9 24 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0582
        2266 582 102 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 24 65
        24 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 24 9 65
        126 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4178 ordered_query0668
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 9 24 62
        126 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4364 ordered_query1670
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 9 62
        24 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4379 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0640 :
    rowColumnCheck integerGrams directData pair2266 640 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0640
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0640
      62 65 10 25 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0640
        2266 640 102 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 25 65
        152 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 25 10 65
        254 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4179 ordered_query0735
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 10 25 62
        254 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4365 ordered_query1737
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 10 62
        152 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0697 :
    rowColumnCheck integerGrams directData pair2266 697 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0697
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0697
      62 65 11 26 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0697
        2266 697 102 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 26 65
        144 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 26 11 65
        246 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4180 ordered_query0802
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 11 26 62
        246 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4366 ordered_query1804
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 11 62
        144 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0753 :
    rowColumnCheck integerGrams directData pair2266 753 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0753
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0753
      62 65 12 27 0
      0 0 0 0
      pair_query2266.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0753
        2266 753 102 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 27 65
        20 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 12 65
        114 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 27 62
        114 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 12 62
        20 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
