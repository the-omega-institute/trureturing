/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/Columns05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0325_2250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/Columns05.coefficient_0325_2250
   digest: Exact coefficient_0325_2250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_2250 :
    rowColumnCheck integerGrams directData pair0325 2250 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2250
      5 5 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2250
        325 2250 0 0 5 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 60 5
        156 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0395 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2257 :
    rowColumnCheck integerGrams directData pair0325 2257 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2257
      5 5 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2257
        325 2257 0 0 5 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 61 5
        24 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_2263 :
    rowColumnCheck integerGrams directData pair0325 2263 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2263
      5 5 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2263
        325 2263 0 0 5 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 62 5
        88 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0397 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2268 :
    rowColumnCheck integerGrams directData pair0325 2268 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2268
      5 5 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2268
        325 2268 0 0 5 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 63 5
        92 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2272 :
    rowColumnCheck integerGrams directData pair0325 2272 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2272
      5 5 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2272
        325 2272 0 0 5 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 64 64 5
        30 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0399 ordered_query4293
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2275 :
    rowColumnCheck integerGrams directData pair0325 2275 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2275
      5 5 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2275
        325 2275 0 0 5 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 65 65 5
        62 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0400 ordered_query4360
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2277 :
    rowColumnCheck integerGrams directData pair0325 2277 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2277
      5 5 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2277
        325 2277 0 0 5 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 66 66 5
        60 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0401 ordered_query4427
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0326_0003 :
    rowColumnCheck integerGrams directData pair0326 3 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0003
      5 6 0 3 0
      0 0 0 0
      pair_query0326.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0003
        326 3 128 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 3 6
        12 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 0 6
        140 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 3 5
        140 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 0 5
        12 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_0068 :
    rowColumnCheck integerGrams directData pair0326 68 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0068
      5 6 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0326.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0068
        326 68 128 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 2 6
        4 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 1 6
        132 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 2 5
        132 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 1 5
        4 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0326_0265 :
    rowColumnCheck integerGrams directData pair0326 265 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0265
      5 6 4 7 0
      0 0 0 0
      pair_query0326.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0265
        326 265 128 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 7 6
        8 1 11 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 4 6
        136 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 7 5
        136 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 4 5
        8 1 21 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_0326 :
    rowColumnCheck integerGrams directData pair0326 326 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0326
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0326
      5 6 5 6 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0326.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0326
        326 326 128 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 6 6
        0 0 5 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 5 6
        128 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 6 5
        128 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 5 5
        0 0 6 5 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0407 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0326_0511 :
    rowColumnCheck integerGrams directData pair0326 511 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0511
      5 6 8 11 0
      0 0 0 0
      pair_query0326.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0511
        326 511 128 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 11 6
        72 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 8 6
        200 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 11 5
        200 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 8 5
        72 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
