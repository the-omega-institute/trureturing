/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch002.coefficient_1102_2272
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1102_2272 :
    rowColumnCheck integerGrams directData pair1102 2272 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2272
      19 19 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2272
        1102 2272 0 0 19 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 64 64 19
        144 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1337 ordered_query4307
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_2275 :
    rowColumnCheck integerGrams directData pair1102 2275 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2275
      19 19 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2275
        1102 2275 0 0 19 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 65 65 19
        176 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1338 ordered_query4374
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_2277 :
    rowColumnCheck integerGrams directData pair1102 2277 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2277
      19 19 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2277
        1102 2277 0 0 19 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 66 66 19
        178 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1339 ordered_query4441
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1103_0007 :
    rowColumnCheck integerGrams directData pair1103 7 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0007
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0007
      19 20 0 7 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1103.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0007
        1103 7 132 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 7 20
        130 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 0 20
        6 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 7 19
        6 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 0 19
        130 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1103_0072 :
    rowColumnCheck integerGrams directData pair1103 72 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0072
      19 20 1 6 0
      0 0 0 0
      pair_query1103.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0072
        1103 72 132 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 6 20
        138 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 1 20
        14 3 10 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 6 19
        14 3 11 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1341 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 1 19
        138 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1103_0136 :
    rowColumnCheck integerGrams directData pair1103 136 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0136
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0136
      19 20 2 5 0
      0 0 0 0
      pair_query1103.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0136
        1103 136 132 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 5 20
        10 2 19 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 2 20
        142 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 5 19
        142 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1342 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 2 19
        10 2 11 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1103_0199 :
    rowColumnCheck integerGrams directData pair1103 199 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0199
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0199
      19 20 3 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1103.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0199
        1103 199 132 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 4 20
        2 1 13 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 3 20
        134 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1277 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 4 19
        134 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1343 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 3 19
        2 1 14 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0563 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1103_0515 :
    rowColumnCheck integerGrams directData pair1103 515 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0515
      19 20 8 15 0
      0 0 0 0
      pair_query1103.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0515
        1103 515 132 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 15 20
        198 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1281 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 8 20
        66 2 13 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 15 19
        66 2 19 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 8 19
        198 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1103_0572 :
    rowColumnCheck integerGrams directData pair1103 572 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0572
    572 pair_query0572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0572
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0572
      19 20 9 14 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1103.permutations pair_query0572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0572
        1103 572 132 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0572
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 14 20
        206 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1282 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 9 20
        74 3 10 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1287 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 14 19
        74 3 13 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1349 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 9 19
        206 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1354 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1103_0628 :
    rowColumnCheck integerGrams directData pair1103 628 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0628
    628 pair_query0628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0628
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0628
      19 20 10 13 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1103.permutations pair_query0628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0628
        1103 628 132 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0628
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 13 20
        78 3 10 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 10 20
        202 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 13 19
        202 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1350 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 10 19
        78 3 12 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1103_0683 :
    rowColumnCheck integerGrams directData pair1103 683 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair0683
    683 pair_query0683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair0683
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair0683
      19 20 11 12 0
      0 0 0 0
      pair_query1103.permutations pair_query0683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair0683
        1103 683 132 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query0683
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 12 20
        70 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 11 20
        194 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1285 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 12 19
        194 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1351 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 11 19
        70 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1103_1103 :
    rowColumnCheck integerGrams directData pair1103 1103 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair1103
    1103 pair_query1103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair1103
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair1103
      19 20 19 20 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1103.permutations pair_query1103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair1103
        1103 1103 132 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query1103
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 20 20
        0 0 19 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 19 20
        132 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 20 19
        132 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 19 19
        0 0 20 19 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1359 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1103_1418 :
    rowColumnCheck integerGrams directData pair1103 1418 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair1418
    1418 pair_query1418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair1418
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair1418
      19 20 26 27 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1103.permutations pair_query1418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair1418
        1103 1418 132 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query1418
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 27 20
        32 1 33 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 26 20
        164 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1300 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 27 19
        164 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1366 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 26 19
        32 1 34 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1383 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1103_1684 :
    rowColumnCheck integerGrams directData pair1103 1684 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair1684
    1684 pair_query1684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair1684
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair1684
      19 20 33 34 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1103.permutations pair_query1684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair1684
        1103 1684 132 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query1684
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 34 20
        34 1 23 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0954 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 34 33 20
        166 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1307 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 34 19
        166 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1373 ordered_query2297
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 33 19
        34 1 24 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0993 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1103_1901 :
    rowColumnCheck integerGrams directData pair1103 1901 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair1901
    1901 pair_query1901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair1901
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair1901
      19 20 40 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1103.permutations pair_query1901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair1901
        1103 1901 132 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query1901
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 41 20
        3 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 41 40 20
        135 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1314 ordered_query2700
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 40 41 19
        135 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1380 ordered_query2766
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 40 19
        3 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1103_2126 :
    rowColumnCheck integerGrams directData pair1103 2126 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair2126
    2126 pair_query2126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair2126
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair2126
      19 20 50 51 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1103.permutations pair_query2126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair2126
        1103 2126 132 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query2126
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 50 51 20
        19 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1323 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 51 50 20
        151 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1324 ordered_query3370
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 50 51 19
        151 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1390 ordered_query3436
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 50 19
        19 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3369
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1103_2251 :
    rowColumnCheck integerGrams directData pair1103 2251 = true := by
  apply row_decoded_column integerGrams directData pair1103 pair2251
    2251 pair_query2251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1103 pair2251
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1103 pair2251
      19 20 60 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1103.permutations pair_query2251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1103 pair2251
        1103 2251 132 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1103 pair_query2251
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 60 61 20
        18 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1333 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 61 60 20
        150 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1334 ordered_query4040
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 60 61 19
        150 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1400 ordered_query4106
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 60 19
        18 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query4039
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1104_0011 :
    rowColumnCheck integerGrams directData pair1104 11 = true := by
  apply row_decoded_column integerGrams directData pair1104 pair0011
    11 pair_query0011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1104 pair0011
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1104 pair0011
      19 21 0 11 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1104.permutations pair_query0011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1104 pair0011
        1104 11 196 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1104 pair_query0011
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 11 21
        130 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 0 21
        70 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 11 19
        70 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 0 19
        130 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1104_0076 :
    rowColumnCheck integerGrams directData pair1104 76 = true := by
  apply row_decoded_column integerGrams directData pair1104 pair0076
    76 pair_query0076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1104 pair0076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1104 pair0076
      19 21 1 10 0
      0 0 0 0
      pair_query1104.permutations pair_query0076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1104 pair0076
        1104 76 196 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1104 pair_query0076
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 10 21
        138 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 1 21
        78 3 10 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 10 19
        78 3 11 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 1 19
        138 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1104_0140 :
    rowColumnCheck integerGrams directData pair1104 140 = true := by
  apply row_decoded_column integerGrams directData pair1104 pair0140
    140 pair_query0140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1104 pair0140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1104 pair0140
      19 21 2 9 0
      0 0 0 0
      pair_query1104.permutations pair_query0140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1104 pair0140
        1104 140 196 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1104 pair_query0140
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 9 21
        10 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 2 21
        206 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 9 19
        206 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 2 19
        10 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1104_0203 :
    rowColumnCheck integerGrams directData pair1104 203 = true := by
  apply row_decoded_column integerGrams directData pair1104 pair0203
    203 pair_query0203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1104 pair0203
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1104 pair0203
      19 21 3 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1104.permutations pair_query0203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1104 pair0203
        1104 203 196 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1104 pair_query0203
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 8 21
        2 1 13 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1276 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 3 21
        198 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1281 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 8 19
        198 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1410 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 3 19
        2 1 15 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0603 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
