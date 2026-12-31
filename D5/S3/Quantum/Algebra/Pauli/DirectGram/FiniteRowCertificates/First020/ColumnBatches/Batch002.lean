/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch002.coefficient_1150_2272
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1150_2272 :
    rowColumnCheck integerGrams directData pair1150 2272 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair2272
      20 20 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair2272
        1150 2272 0 0 20 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 64 20
        20 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_2275 :
    rowColumnCheck integerGrams directData pair1150 2275 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair2275
      20 20 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair2275
        1150 2275 0 0 20 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 65 20
        52 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_2277 :
    rowColumnCheck integerGrams directData pair1150 2277 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair2277
      20 20 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair2277
        1150 2277 0 0 20 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 66 20
        54 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1151_0012 :
    rowColumnCheck integerGrams directData pair1151 12 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0012
      20 21 0 12 0
      0 0 0 0
      pair_query1151.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0012
        1151 12 64 1 14 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 12 21
        6 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 0 21
        70 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 12 20
        70 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 0 20
        6 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_0079 :
    rowColumnCheck integerGrams directData pair1151 79 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0079
      20 21 1 13 0
      0 0 0 0
      pair_query1151.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0079
        1151 79 64 1 14 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 13 21
        14 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1341 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 1 21
        78 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 13 20
        78 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 1 20
        14 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_0145 :
    rowColumnCheck integerGrams directData pair1151 145 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0145
      20 21 2 14 0
      0 0 0 0
      pair_query1151.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0145
        1151 145 64 1 14 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 14 21
        142 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1342 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 2 21
        206 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 14 20
        206 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 2 20
        142 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_0210 :
    rowColumnCheck integerGrams directData pair1151 210 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0210
      20 21 3 15 0
      0 0 0 0
      pair_query1151.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0210
        1151 210 64 1 14 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 15 21
        134 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 3 21
        198 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 15 20
        198 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 3 20
        134 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_0266 :
    rowColumnCheck integerGrams directData pair1151 266 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0266
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0266
      20 21 4 8 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1151.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0266
        1151 266 64 1 14 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 8 21
        2 1 14 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 4 21
        66 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1348 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 8 20
        66 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 4 20
        2 1 15 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0604 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1151_0329 :
    rowColumnCheck integerGrams directData pair1151 329 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0329
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0329
      20 21 5 9 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0329
        1151 329 64 1 14 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 9 21
        10 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 5 21
        74 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1349 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 9 20
        74 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1412 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 5 20
        10 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1151_0391 :
    rowColumnCheck integerGrams directData pair1151 391 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0391
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0391
      20 21 6 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0391
        1151 391 64 1 14 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 10 21
        138 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 6 21
        202 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1350 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 10 20
        202 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1413 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 6 20
        138 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1151_0452 :
    rowColumnCheck integerGrams directData pair1151 452 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0452
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0452
      20 21 7 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0452
        1151 452 64 1 14 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 11 21
        130 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 7 21
        194 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1351 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 11 20
        194 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1414 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 7 20
        130 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1151_0958 :
    rowColumnCheck integerGrams directData pair1151 958 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair0958
      20 21 16 22 0
      0 0 0 0
      pair_query1151.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair0958
        1151 958 64 1 14 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 22 21
        4 1 14 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 16 21
        68 1 24 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 22 20
        68 1 14 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 16 20
        4 1 24 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0964 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_1151 :
    rowColumnCheck integerGrams directData pair1151 1151 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1151
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1151
      20 21 20 21 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1151.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1151
        1151 1151 64 1 14 14 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 21 21
        0 0 20 21 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 20 21
        64 1 34 34 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 21 20
        64 1 24 24 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 20 20
        0 0 21 20 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1427 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1151_1294 :
    rowColumnCheck integerGrams directData pair1151 1294 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1294
      20 21 23 29 0
      0 0 0 0
      pair_query1151.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1294
        1151 1294 64 1 14 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 29 21
        36 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 23 21
        100 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 29 20
        100 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 23 20
        36 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_1459 :
    rowColumnCheck integerGrams directData pair1151 1459 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1459
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1459
      20 21 27 28 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1151.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1459
        1151 1459 64 1 14 15 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 28 21
        32 1 34 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 27 21
        96 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 28 20
        96 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 27 20
        32 1 35 24 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1151_1581 :
    rowColumnCheck integerGrams directData pair1151 1581 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1581
      20 21 30 36 0
      0 0 0 0
      pair_query1151.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1581
        1151 1581 64 1 14 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 36 21
        38 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 30 21
        102 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1376 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 36 20
        102 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 30 20
        38 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_1718 :
    rowColumnCheck integerGrams directData pair1151 1718 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1718
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1718
      20 21 34 35 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1151.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1718
        1151 1718 64 1 14 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 35 21
        34 1 24 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 34 21
        98 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1375 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 35 20
        98 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 34 20
        34 1 25 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1034 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1151_1819 :
    rowColumnCheck integerGrams directData pair1151 1819 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1819
      20 21 37 43 0
      0 0 0 0
      pair_query1151.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1819
        1151 1819 64 1 14 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 43 21
        7 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 37 21
        71 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 43 20
        71 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 37 20
        7 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_1928 :
    rowColumnCheck integerGrams directData pair1151 1928 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair1928
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair1928
      20 21 41 42 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair1928
        1151 1928 64 1 14 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 42 21
        3 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 41 21
        67 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1382 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 42 20
        67 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1448 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 41 20
        3 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1449 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1151_2074 :
    rowColumnCheck integerGrams directData pair1151 2074 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair2074
      20 21 47 53 0
      0 0 0 0
      pair_query1151.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair2074
        1151 2074 64 1 14 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 53 21
        23 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 47 21
        87 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 53 20
        87 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 47 20
        23 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1151_2143 :
    rowColumnCheck integerGrams directData pair1151 2143 = true := by
  apply row_decoded_column integerGrams directData pair1151 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1151 pair2143
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1151 pair2143
      20 21 51 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1151.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1151 pair2143
        1151 2143 64 1 14 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1151 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 52 21
        19 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 51 21
        83 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1392 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 52 20
        83 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 51 20
        19 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
