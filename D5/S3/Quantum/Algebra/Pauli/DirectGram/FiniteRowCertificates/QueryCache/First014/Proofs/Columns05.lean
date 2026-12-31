/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/Columns05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0847_2250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/Columns05.coefficient_0847_2250
   digest: Exact coefficient_0847_2250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0847_2250 :
    rowColumnCheck integerGrams directData pair0847 2250 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2250
      14 14 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query0847.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2250
        847 2250 0 0 14 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0998 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 60 60 14
        88 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0998 ordered_query4034
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0847_2257 :
    rowColumnCheck integerGrams directData pair0847 2257 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2257
      14 14 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query0847.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2257
        847 2257 0 0 14 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0999 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 61 14
        220 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0999 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0847_2263 :
    rowColumnCheck integerGrams directData pair0847 2263 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2263
      14 14 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query0847.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2263
        847 2263 0 0 14 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 62 14
        156 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1000 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0847_2268 :
    rowColumnCheck integerGrams directData pair0847 2268 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2268
      14 14 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0847.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2268
        847 2268 0 0 14 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 63 63 14
        152 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1001 ordered_query4235
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0847_2272 :
    rowColumnCheck integerGrams directData pair0847 2272 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2272
      14 14 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0847.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2272
        847 2272 0 0 14 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 64 64 14
        218 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1002 ordered_query4302
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0847_2275 :
    rowColumnCheck integerGrams directData pair0847 2275 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2275
      14 14 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0847.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2275
        847 2275 0 0 14 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 65 65 14
        250 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1003 ordered_query4369
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0847_2277 :
    rowColumnCheck integerGrams directData pair0847 2277 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair2277
      14 14 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0847.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair2277
        847 2277 0 0 14 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 66 66 14
        248 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1004 ordered_query4436
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0848_0001 :
    rowColumnCheck integerGrams directData pair0848 1 = true := by
  apply row_decoded_column integerGrams directData pair0848 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0848 pair0001
      14 15 0 1 0
      0 0 0 0
      pair_query0848.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0848 pair0001
        848 1 8 1 13 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 1 15
        200 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 0 15
        192 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 1 14
        192 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 0 14
        200 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0848_0134 :
    rowColumnCheck integerGrams directData pair0848 134 = true := by
  apply row_decoded_column integerGrams directData pair0848 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0848 pair0134
      14 15 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0848.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0848 pair0134
        848 134 8 1 13 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 3 15
        64 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 2 15
        72 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 3 14
        72 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1007 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 2 14
        64 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1008 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0848_0263 :
    rowColumnCheck integerGrams directData pair0848 263 = true := by
  apply row_decoded_column integerGrams directData pair0848 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0848 pair0263
      14 15 4 5 0
      0 0 0 0
      pair_query0848.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0848 pair0263
        848 263 8 1 13 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 5 15
        204 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 4 15
        196 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 5 14
        196 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 4 14
        204 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1010 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0848_0388 :
    rowColumnCheck integerGrams directData pair0848 388 = true := by
  apply row_decoded_column integerGrams directData pair0848 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0388
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0848 pair0388
      14 15 6 7 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0848.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0848 pair0388
        848 388 8 1 13 11 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 7 15
        68 1 32 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 6 15
        76 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 7 14
        76 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1011 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 6 14
        68 1 33 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0848_0509 :
    rowColumnCheck integerGrams directData pair0848 509 = true := by
  apply row_decoded_column integerGrams directData pair0848 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0848 pair0509
      14 15 8 9 0
      0 0 0 0
      pair_query0848.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0848 pair0509
        848 509 8 1 13 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 9 15
        140 2 25 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 8 15
        132 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 9 14
        132 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 8 14
        140 2 27 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
