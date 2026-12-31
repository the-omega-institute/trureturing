/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Columns06
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2159_0571 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Columns06.coefficient_2159_0571
   digest: Exact coefficient_2159_0571 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2159_0571 :
    rowColumnCheck integerGrams directData pair2159 571 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0571
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair0571
      52 53 9 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair0571
        2159 571 4 1 18 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 13 53
        25 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 9 53
        29 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3497 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 13 52
        29 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3560 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 9 52
        25 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3564 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_0629 :
    rowColumnCheck integerGrams directData pair2159 629 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0629
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair0629
      52 53 10 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair0629
        2159 629 4 1 18 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 14 53
        153 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 10 53
        157 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 14 52
        157 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3561 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 10 52
        153 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3565 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_0686 :
    rowColumnCheck integerGrams directData pair2159 686 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0686
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair0686
      52 53 11 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair0686
        2159 686 4 1 18 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 15 53
        145 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3495 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 11 53
        149 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3499 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 15 52
        149 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3562 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 11 52
        145 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3566 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_0956 :
    rowColumnCheck integerGrams directData pair2159 956 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair0956
      52 53 16 20 0
      0 0 0 0
      pair_query2159.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair0956
        2159 956 4 1 18 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 20 53
        87 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3500 ordered_query1393
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 16 53
        83 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3504 ordered_query1125
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 16 20 52
        83 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3567 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 20 16 52
        87 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3571 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2159_1198 :
    rowColumnCheck integerGrams directData pair2159 1198 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1198
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1198
      52 53 21 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1198
        2159 1198 4 1 18 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 22 53
        19 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 21 53
        23 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3506 ordered_query1460
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 21 22 52
        23 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3572 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 21 52
        19 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3573 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_1292 :
    rowColumnCheck integerGrams directData pair2159 1292 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1292
      52 53 23 27 0
      0 0 0 0
      pair_query2159.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1292
        2159 1292 4 1 18 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 27 53
        119 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query1862
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 23 53
        115 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 27 52
        115 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3574 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 27 23 52
        119 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3578 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2159_1499 :
    rowColumnCheck integerGrams directData pair2159 1499 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1499
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1499
      52 53 28 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1499
        2159 1499 4 1 18 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 29 53
        51 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 28 53
        55 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3513 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 29 52
        55 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3579 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 28 52
        51 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3580 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_1579 :
    rowColumnCheck integerGrams directData pair2159 1579 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1579
      52 53 30 34 0
      0 0 0 0
      pair_query2159.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1579
        2159 1579 4 1 18 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 34 53
        117 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3514 ordered_query2331
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 30 53
        113 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3518 ordered_query2063
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 30 34 52
        113 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3581 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 34 30 52
        117 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3585 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2159_1751 :
    rowColumnCheck integerGrams directData pair2159 1751 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1751
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1751
      52 53 35 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2159.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1751
        2159 1751 4 1 18 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 36 53
        49 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 35 53
        53 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3520 ordered_query2398
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 35 36 52
        53 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3586 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 35 52
        49 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3587 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2159_1817 :
    rowColumnCheck integerGrams directData pair2159 1817 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1817
      52 53 37 41 0
      0 0 0 0
      pair_query2159.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1817
        2159 1817 4 1 18 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 41 53
        84 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3521 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 37 53
        80 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3525 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 41 52
        80 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 37 52
        84 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2159_1954 :
    rowColumnCheck integerGrams directData pair2159 1954 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1954
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair1954
      52 53 42 43 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2159.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair1954
        2159 1954 4 1 18 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 43 53
        16 1 25 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 42 53
        20 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3527 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 43 52
        20 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 42 52
        16 1 26 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1075 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2159_2072 :
    rowColumnCheck integerGrams directData pair2159 2072 = true := by
  apply row_decoded_column integerGrams directData pair2159 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair2072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2159 pair2072
      52 53 47 51 0
      0 0 0 0
      pair_query2159.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2159 pair2072
        2159 2072 4 1 18 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2159 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 51 53
        68 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 47 53
        64 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 51 52
        64 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 47 52
        68 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
