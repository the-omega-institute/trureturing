/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns06
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2108_0626 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns06.coefficient_2108_0626
   digest: Exact coefficient_2108_0626 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2108_0626 :
    rowColumnCheck integerGrams directData pair2108 626 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0626
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0626
      49 50 10 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0626
        2108 626 8 1 18 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 11 50
        85 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 10 50
        93 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0720
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 10 11 49
        93 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3360 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 10 49
        85 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3361 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_0739 :
    rowColumnCheck integerGrams directData pair2108 739 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0739
      49 50 12 13 0
      0 0 0 0
      pair_query2108.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0739
        2108 739 8 1 18 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 13 50
        217 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 12 50
        209 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 13 49
        209 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 12 49
        217 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_0848 :
    rowColumnCheck integerGrams directData pair2108 848 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0848
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0848
      49 50 14 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0848
        2108 848 8 1 18 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 15 50
        81 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 14 50
        89 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0988
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 14 15 49
        89 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3364 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 14 49
        81 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3365 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_0953 :
    rowColumnCheck integerGrams directData pair2108 953 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0953
      49 50 16 17 0
      0 0 0 0
      pair_query2108.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0953
        2108 953 8 1 18 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 17 50
        155 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 16 50
        147 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 17 49
        147 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 16 49
        155 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1054 :
    rowColumnCheck integerGrams directData pair2108 1054 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1054
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1054
      49 50 18 19 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1054
        2108 1054 8 1 18 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 19 50
        19 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 18 50
        27 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1256
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 18 19 49
        27 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3368 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 18 49
        19 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3369 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1289 :
    rowColumnCheck integerGrams directData pair2108 1289 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1289
      49 50 23 24 0
      0 0 0 0
      pair_query2108.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1289
        2108 1289 8 1 18 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 24 50
        187 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 23 50
        179 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 24 49
        179 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 23 49
        187 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1376 :
    rowColumnCheck integerGrams directData pair2108 1376 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1376
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1376
      49 50 25 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1376
        2108 1376 8 1 18 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 26 50
        51 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 25 50
        59 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 26 49
        59 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3375 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 25 49
        51 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3376 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1576 :
    rowColumnCheck integerGrams directData pair2108 1576 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1576
      49 50 30 31 0
      0 0 0 0
      pair_query2108.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1576
        2108 1576 8 1 18 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 31 50
        185 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 30 50
        177 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 31 49
        177 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 30 49
        185 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1649 :
    rowColumnCheck integerGrams directData pair2108 1649 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1649
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1649
      49 50 32 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1649
        2108 1649 8 1 18 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 33 50
        49 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 32 50
        57 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 32 33 49
        57 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3382 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 32 49
        49 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3383 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1814 :
    rowColumnCheck integerGrams directData pair2108 1814 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1814
      49 50 37 38 0
      0 0 0 0
      pair_query2108.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1814
        2108 1814 8 1 18 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 38 50
        152 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 37 50
        144 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 38 49
        144 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 37 49
        152 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1873 :
    rowColumnCheck integerGrams directData pair2108 1873 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1873
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1873
      49 50 39 40 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2108.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1873
        2108 1873 8 1 18 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 40 50
        16 1 22 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 39 50
        24 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 40 49
        24 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 39 49
        16 1 23 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2108_2069 :
    rowColumnCheck integerGrams directData pair2108 2069 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair2069
      49 50 47 48 0
      0 0 0 0
      pair_query2108.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair2069
        2108 2069 8 1 18 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 48 50
        136 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 47 50
        128 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 48 49
        128 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 47 49
        136 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
