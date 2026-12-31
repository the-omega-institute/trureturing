/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0387_2250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns05.coefficient_0387_2250
   digest: Exact coefficient_0387_2250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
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

theorem coefficient_0387_2250 :
    rowColumnCheck integerGrams directData pair0387 2250 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2250
      6 6 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2250
        387 2250 0 0 6 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 60 6
        28 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2257 :
    rowColumnCheck integerGrams directData pair0387 2257 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2257
      6 6 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2257
        387 2257 0 0 6 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 61 6
        152 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_2263 :
    rowColumnCheck integerGrams directData pair0387 2263 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2263
      6 6 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2263
        387 2263 0 0 6 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 62 6
        216 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2268 :
    rowColumnCheck integerGrams directData pair0387 2268 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2268
      6 6 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2268
        387 2268 0 0 6 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 63 6
        220 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2272 :
    rowColumnCheck integerGrams directData pair0387 2272 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2272
      6 6 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2272
        387 2272 0 0 6 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 64 6
        158 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2275 :
    rowColumnCheck integerGrams directData pair0387 2275 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2275
      6 6 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2275
        387 2275 0 0 6 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 65 6
        190 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2277 :
    rowColumnCheck integerGrams directData pair0387 2277 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2277
      6 6 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2277
        387 2277 0 0 6 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 66 6
        188 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0388_0001 :
    rowColumnCheck integerGrams directData pair0388 1 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0001
      6 7 0 1 0
      0 0 0 0
      pair_query0388.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0001
        388 1 8 1 11 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 1 7
        140 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 0 7
        132 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 1 6
        132 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 0 6
        140 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_0134 :
    rowColumnCheck integerGrams directData pair0388 134 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0134
      6 7 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0388.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0134
        388 134 8 1 11 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 3 7
        4 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 2 7
        12 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 3 6
        12 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0471 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 2 6
        4 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0388_0263 :
    rowColumnCheck integerGrams directData pair0388 263 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0263
      6 7 4 5 0
      0 0 0 0
      pair_query0388.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0263
        388 263 8 1 11 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 5 7
        136 1 11 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 4 7
        128 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 5 6
        128 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 4 6
        136 1 31 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_0388 :
    rowColumnCheck integerGrams directData pair0388 388 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0388
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0388
      6 7 6 7 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0388.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0388
        388 388 8 1 11 11 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 7 7
        0 0 6 7 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 6 7
        8 1 21 21 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 7 6
        8 1 31 31 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 6 6
        0 0 7 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0475 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0388_0509 :
    rowColumnCheck integerGrams directData pair0388 509 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0509
      6 7 8 9 0
      0 0 0 0
      pair_query0388.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0509
        388 509 8 1 11 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 9 7
        200 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 8 7
        192 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 9 6
        192 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 8 6
        200 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
