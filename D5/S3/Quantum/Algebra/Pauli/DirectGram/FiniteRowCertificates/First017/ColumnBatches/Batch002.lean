/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch002.coefficient_1003_2272
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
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

theorem coefficient_1003_2272 :
    rowColumnCheck integerGrams directData pair1003 2272 = true := by
  apply row_decoded_column integerGrams directData pair1003 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1003 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1003 pair2272
      17 17 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1003.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1003 pair2272
        1003 2272 0 0 17 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1003 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 64 17
        24 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1203 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1003_2275 :
    rowColumnCheck integerGrams directData pair1003 2275 = true := by
  apply row_decoded_column integerGrams directData pair1003 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1003 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1003 pair2275
      17 17 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1003.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1003 pair2275
        1003 2275 0 0 17 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1003 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 65 65 17
        56 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1204 ordered_query4372
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1003_2277 :
    rowColumnCheck integerGrams directData pair1003 2277 = true := by
  apply row_decoded_column integerGrams directData pair1003 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1003 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1003 pair2277
      17 17 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1003.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1003 pair2277
        1003 2277 0 0 17 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1003 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 66 66 17
        58 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1205 ordered_query4439
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1004_0003 :
    rowColumnCheck integerGrams directData pair1004 3 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0003
      17 18 0 3 0
      0 0 0 0
      pair_query1004.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0003
        1004 3 128 1 14 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 3 18
        10 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1139 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 0 18
        138 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 3 17
        138 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1206 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 0 17
        10 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_0068 :
    rowColumnCheck integerGrams directData pair1004 68 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0068
      17 18 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1004.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0068
        1004 68 128 1 14 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 2 18
        2 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1140 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 1 18
        130 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1141 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 2 17
        130 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1207 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 1 17
        2 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1004_0265 :
    rowColumnCheck integerGrams directData pair1004 265 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0265
      17 18 4 7 0
      0 0 0 0
      pair_query1004.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0265
        1004 265 128 1 14 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 7 18
        14 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1143 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 4 18
        142 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1146 ordered_query0286
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 4 7 17
        142 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1210 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 4 17
        14 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1213 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_0326 :
    rowColumnCheck integerGrams directData pair1004 326 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0326
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0326
      17 18 5 6 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0326
        1004 326 128 1 14 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 6 18
        6 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1144 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 5 18
        134 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1145 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 6 17
        134 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1211 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 5 17
        6 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1212 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1004_0511 :
    rowColumnCheck integerGrams directData pair1004 511 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0511
      17 18 8 11 0
      0 0 0 0
      pair_query1004.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0511
        1004 511 128 1 14 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 11 18
        78 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 11 8 18
        206 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1150 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 11 17
        206 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1214 ordered_query0754
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 8 17
        78 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_0568 :
    rowColumnCheck integerGrams directData pair1004 568 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0568
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0568
      17 18 9 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0568
        1004 568 128 1 14 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 10 18
        70 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1148 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 9 18
        198 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1149 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 10 17
        198 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1215 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 9 17
        70 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1216 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1004_0741 :
    rowColumnCheck integerGrams directData pair1004 741 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0741
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0741
      17 18 12 15 0
      0 0 0 0
      pair_query1004.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0741
        1004 741 128 1 14 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 15 18
        74 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1023
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 12 18
        202 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1154 ordered_query0822
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 12 15 17
        202 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1218 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 15 12 17
        74 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1221 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_0794 :
    rowColumnCheck integerGrams directData pair1004 794 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0794
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0794
      17 18 13 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0794
        1004 794 128 1 14 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 14 18
        66 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1152 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 13 18
        194 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1153 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 14 17
        194 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1219 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 13 17
        66 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1220 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1004_0955 :
    rowColumnCheck integerGrams directData pair1004 955 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair0955
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair0955
      17 18 16 19 0
      0 0 0 0
      pair_query1004.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair0955
        1004 955 128 1 14 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 19 18
        8 1 14 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 16 18
        136 1 24 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 19 17
        136 1 14 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 16 17
        8 1 24 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0964 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_1004 :
    rowColumnCheck integerGrams directData pair1004 1004 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1004
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1004
      17 18 17 18 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1004.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1004
        1004 1004 128 1 14 14 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 18 18
        0 0 17 18 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 17 18
        128 1 34 34 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 18 17
        128 1 24 24 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 17 17
        0 0 18 17 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1223 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1004_1291 :
    rowColumnCheck integerGrams directData pair1004 1291 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1291
      17 18 23 26 0
      0 0 0 0
      pair_query1004.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1291
        1004 1291 128 1 14 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 26 18
        40 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 23 18
        168 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 26 17
        168 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1229 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 23 17
        40 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1232 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_1333 :
    rowColumnCheck integerGrams directData pair1004 1333 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1333
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1333
      17 18 24 25 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1004.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1333
        1004 1333 128 1 14 15 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 25 18
        32 1 31 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 24 18
        160 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1164 ordered_query1626
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 24 25 17
        160 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1230 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 24 17
        32 1 32 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1301 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1004_1578 :
    rowColumnCheck integerGrams directData pair1004 1578 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1578
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1578
      17 18 30 33 0
      0 0 0 0
      pair_query1004.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1578
        1004 1578 128 1 14 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 33 18
        42 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query2229
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 30 18
        170 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1172 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 33 17
        170 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 33 30 17
        42 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1239 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_1613 :
    rowColumnCheck integerGrams directData pair1004 1613 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1613
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1613
      17 18 31 32 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1004.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1613
        1004 1613 128 1 14 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 32 18
        34 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 31 18
        162 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1171 ordered_query2095
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 31 32 17
        162 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1237 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 31 17
        34 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1004_1816 :
    rowColumnCheck integerGrams directData pair1004 1816 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1816
      17 18 37 40 0
      0 0 0 0
      pair_query1004.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1816
        1004 1816 128 1 14 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 37 40 18
        11 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1176 ordered_query2698
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 40 37 18
        139 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1179 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 40 17
        139 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1243 ordered_query2697
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 40 37 17
        11 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1246 ordered_query2496
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_1844 :
    rowColumnCheck integerGrams directData pair1004 1844 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair1844
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair1844
      17 18 38 39 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair1844
        1004 1844 128 1 14 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 38 39 18
        3 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1177 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 39 38 18
        131 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1178 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 39 17
        131 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1244 ordered_query2630
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 38 17
        3 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1245 ordered_query2563
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1004_2071 :
    rowColumnCheck integerGrams directData pair1004 2071 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair2071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair2071
      17 18 47 50 0
      0 0 0 0
      pair_query1004.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair2071
        1004 2071 128 1 14 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 47 50 18
        27 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1186 ordered_query3368
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 50 47 18
        155 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1189 ordered_query3167
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 47 50 17
        155 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1253 ordered_query3367
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 50 47 17
        27 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1256 ordered_query3166
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1004_2089 :
    rowColumnCheck integerGrams directData pair1004 2089 = true := by
  apply row_decoded_column integerGrams directData pair1004 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1004 pair2089
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1004 pair2089
      17 18 48 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1004.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1004 pair2089
        1004 2089 128 1 14 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1004 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 48 49 18
        19 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1187 ordered_query3301
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 49 48 18
        147 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1188 ordered_query3234
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 48 49 17
        147 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1254 ordered_query3300
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 49 48 17
        19 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1255 ordered_query3233
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
