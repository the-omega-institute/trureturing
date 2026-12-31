/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch002.coefficient_2088_2277
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2088_2277 :
    rowColumnCheck integerGrams directData pair2088 2277 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair2277
      48 48 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair2277
        2088 2277 0 0 48 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 66 48
        41 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2089_0003 :
    rowColumnCheck integerGrams directData pair2089 3 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0003
      48 49 0 3 0
      0 0 0 0
      pair_query2089.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0003
        2089 3 128 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 3 49
        25 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3216 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 0 49
        153 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 3 48
        153 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 0 48
        25 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_0068 :
    rowColumnCheck integerGrams directData pair2089 68 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0068
      48 49 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2089.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0068
        2089 68 128 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 2 49
        17 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3217 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 1 49
        145 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3218 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 2 48
        145 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 1 48
        17 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2089_0265 :
    rowColumnCheck integerGrams directData pair2089 265 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0265
      48 49 4 7 0
      0 0 0 0
      pair_query2089.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0265
        2089 265 128 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 7 49
        29 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 4 49
        157 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 7 48
        157 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 4 48
        29 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_0326 :
    rowColumnCheck integerGrams directData pair2089 326 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0326
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0326
      48 49 5 6 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0326
        2089 326 128 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 6 49
        21 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3221 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 5 49
        149 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3222 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 6 48
        149 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 5 48
        21 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_0511 :
    rowColumnCheck integerGrams directData pair2089 511 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0511
      48 49 8 11 0
      0 0 0 0
      pair_query2089.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0511
        2089 511 128 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 11 49
        93 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 11 8 49
        221 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3227 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 11 48
        221 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0785
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 8 48
        93 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_0568 :
    rowColumnCheck integerGrams directData pair2089 568 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0568
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0568
      48 49 9 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0568
        2089 568 128 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 10 49
        85 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3225 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 10 9 49
        213 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3226 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 10 48
        213 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0718
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 9 48
        85 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_0741 :
    rowColumnCheck integerGrams directData pair2089 741 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0741
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0741
      48 49 12 15 0
      0 0 0 0
      pair_query2089.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0741
        2089 741 128 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 15 49
        89 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3228 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 12 49
        217 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 15 48
        217 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 12 48
        89 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_0794 :
    rowColumnCheck integerGrams directData pair2089 794 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0794
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0794
      48 49 13 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0794
        2089 794 128 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 14 49
        81 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3229 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 14 13 49
        209 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3230 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 14 48
        209 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0986
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 13 48
        81 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_0955 :
    rowColumnCheck integerGrams directData pair2089 955 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair0955
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair0955
      48 49 16 19 0
      0 0 0 0
      pair_query2089.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair0955
        2089 955 128 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 19 49
        27 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3232 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 19 16 49
        155 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3235 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 19 48
        155 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1321
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 16 48
        27 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_1004 :
    rowColumnCheck integerGrams directData pair2089 1004 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1004
      48 49 17 18 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1004
        2089 1004 128 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 18 49
        19 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3233 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 18 17 49
        147 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3234 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 18 48
        147 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1254
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 17 48
        19 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_1291 :
    rowColumnCheck integerGrams directData pair2089 1291 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1291
      48 49 23 26 0
      0 0 0 0
      pair_query2089.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1291
        2089 1291 128 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 26 49
        59 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 23 49
        187 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 26 48
        187 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 23 48
        59 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_1333 :
    rowColumnCheck integerGrams directData pair2089 1333 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1333
      48 49 24 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1333
        2089 1333 128 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 25 49
        51 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3240 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 24 49
        179 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3241 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 25 48
        179 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 24 48
        51 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_1578 :
    rowColumnCheck integerGrams directData pair2089 1578 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1578
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1578
      48 49 30 33 0
      0 0 0 0
      pair_query2089.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1578
        2089 1578 128 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 30 33 49
        57 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3246 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 33 30 49
        185 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3249 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 33 48
        185 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2259
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 30 48
        57 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2058
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_1613 :
    rowColumnCheck integerGrams directData pair2089 1613 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1613
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1613
      48 49 31 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2089.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1613
        2089 1613 128 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 32 49
        49 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3247 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 32 31 49
        177 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3248 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 32 48
        177 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2192
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 31 48
        49 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2089_1816 :
    rowColumnCheck integerGrams directData pair2089 1816 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1816
      48 49 37 40 0
      0 0 0 0
      pair_query2089.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1816
        2089 1816 128 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 40 49
        24 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 37 49
        152 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3256 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 40 48
        152 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 37 48
        24 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_1844 :
    rowColumnCheck integerGrams directData pair2089 1844 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair1844
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair1844
      48 49 38 39 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2089.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair1844
        2089 1844 128 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 39 49
        16 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 38 49
        144 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3255 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 39 48
        144 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 38 48
        16 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2089_2071 :
    rowColumnCheck integerGrams directData pair2089 2071 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair2071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair2071
      48 49 47 50 0
      0 0 0 0
      pair_query2089.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair2071
        2089 2071 128 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 50 49
        8 1 18 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 47 49
        136 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 50 48
        136 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 47 48
        8 1 28 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2089_2089 :
    rowColumnCheck integerGrams directData pair2089 2089 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair2089
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair2089
      48 49 48 49 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2089.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair2089
        2089 2089 128 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 49 49
        0 0 48 49 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 48 49
        128 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 49 48
        128 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 48 48
        0 0 49 48 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3331 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2089_2226 :
    rowColumnCheck integerGrams directData pair2089 2226 = true := by
  apply row_decoded_column integerGrams directData pair2089 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2089 pair2226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2089 pair2226
      48 49 57 60 0
      0 0 0 0
      pair_query2089.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2089 pair2226
        2089 2226 128 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2089 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 60 49
        9 2 21 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 57 49
        137 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 60 48
        137 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 57 48
        9 2 22 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
