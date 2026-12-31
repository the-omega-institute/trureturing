/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch002.coefficient_2243_0001
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2243_0001 :
    rowColumnCheck integerGrams directData pair2243 1 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0001
      59 60 0 1 0
      0 0 0 0
      pair_query2243.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0001
        2243 1 8 1 19 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 1 60
        152 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 0 60
        144 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 1 59
        144 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 0 59
        152 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_0134 :
    rowColumnCheck integerGrams directData pair2243 134 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0134
      59 60 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2243.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0134
        2243 134 8 1 19 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 3 60
        16 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 2 60
        24 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3956 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 3 59
        24 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4022 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 2 59
        16 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4023 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2243_0263 :
    rowColumnCheck integerGrams directData pair2243 263 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0263
      59 60 4 5 0
      0 0 0 0
      pair_query2243.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0263
        2243 263 8 1 19 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 5 60
        156 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 4 60
        148 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3958 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 5 59
        148 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 4 59
        156 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_0388 :
    rowColumnCheck integerGrams directData pair2243 388 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0388
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0388
      59 60 6 7 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0388
        2243 388 8 1 19 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 7 60
        20 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3959 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 7 6 60
        28 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3960 ordered_query0462
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 6 7 59
        28 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4026 ordered_query0528
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 6 59
        20 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4027 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_0509 :
    rowColumnCheck integerGrams directData pair2243 509 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0509
      59 60 8 9 0
      0 0 0 0
      pair_query2243.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0509
        2243 509 8 1 19 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 9 60
        220 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 8 60
        212 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3962 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 9 59
        212 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 8 59
        220 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_0626 :
    rowColumnCheck integerGrams directData pair2243 626 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0626
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0626
      59 60 10 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0626
        2243 626 8 1 19 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 11 60
        84 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3963 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 11 10 60
        92 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3964 ordered_query0730
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 10 11 59
        92 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4030 ordered_query0796
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 10 59
        84 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4031 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_0739 :
    rowColumnCheck integerGrams directData pair2243 739 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0739
      59 60 12 13 0
      0 0 0 0
      pair_query2243.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0739
        2243 739 8 1 19 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 13 60
        216 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 13 12 60
        208 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3966 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 13 59
        208 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4032 ordered_query0930
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 12 59
        216 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_0848 :
    rowColumnCheck integerGrams directData pair2243 848 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0848
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0848
      59 60 14 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0848
        2243 848 8 1 19 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 15 60
        80 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3967 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 15 14 60
        88 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3968 ordered_query0998
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 14 15 59
        88 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4034 ordered_query1064
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 14 59
        80 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4035 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_0953 :
    rowColumnCheck integerGrams directData pair2243 953 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair0953
      59 60 16 17 0
      0 0 0 0
      pair_query2243.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair0953
        2243 953 8 1 19 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 17 60
        154 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 16 60
        146 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 17 59
        146 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 16 59
        154 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_1054 :
    rowColumnCheck integerGrams directData pair2243 1054 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1054
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1054
      59 60 18 19 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1054
        2243 1054 8 1 19 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 19 60
        18 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3971 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 18 60
        26 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3972 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 19 59
        26 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4038 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 18 59
        18 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4039 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_1289 :
    rowColumnCheck integerGrams directData pair2243 1289 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1289
      59 60 23 24 0
      0 0 0 0
      pair_query2243.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1289
        2243 1289 8 1 19 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 24 60
        186 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 23 60
        178 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 24 59
        178 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 23 59
        186 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_1376 :
    rowColumnCheck integerGrams directData pair2243 1376 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1376
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1376
      59 60 25 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1376
        2243 1376 8 1 19 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 26 60
        50 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3978 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 25 60
        58 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3979 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 26 59
        58 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4045 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 25 59
        50 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4046 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_1576 :
    rowColumnCheck integerGrams directData pair2243 1576 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1576
      59 60 30 31 0
      0 0 0 0
      pair_query2243.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1576
        2243 1576 8 1 19 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 31 60
        184 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3983 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 30 60
        176 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 31 59
        176 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 30 59
        184 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4051 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_1649 :
    rowColumnCheck integerGrams directData pair2243 1649 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1649
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1649
      59 60 32 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2243.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1649
        2243 1649 8 1 19 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 33 60
        48 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3985 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 33 32 60
        56 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3986 ordered_query2204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 32 33 59
        56 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4052 ordered_query2270
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 32 59
        48 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4053 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2243_1814 :
    rowColumnCheck integerGrams directData pair2243 1814 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1814
      59 60 37 38 0
      0 0 0 0
      pair_query2243.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1814
        2243 1814 8 1 19 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 38 60
        153 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 37 60
        145 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 38 59
        145 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 37 59
        153 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_1873 :
    rowColumnCheck integerGrams directData pair2243 1873 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair1873
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair1873
      59 60 39 40 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2243.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair1873
        2243 1873 8 1 19 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 40 60
        17 1 32 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 39 60
        25 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3993 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 40 59
        25 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4059 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 39 59
        17 1 33 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2243_2069 :
    rowColumnCheck integerGrams directData pair2243 2069 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair2069
      59 60 47 48 0
      0 0 0 0
      pair_query2243.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair2069
        2243 2069 8 1 19 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 48 60
        137 2 25 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 47 60
        129 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 48 59
        129 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 47 59
        137 2 27 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_2108 :
    rowColumnCheck integerGrams directData pair2243 2108 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair2108
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair2108
      59 60 49 50 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2243.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair2108
        2243 2108 8 1 19 18 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 50 60
        1 1 32 23 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 49 60
        9 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4003 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 50 59
        9 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 49 59
        1 1 33 22 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2243_2224 :
    rowColumnCheck integerGrams directData pair2243 2224 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair2224
      59 60 57 58 0
      0 0 0 0
      pair_query2243.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair2224
        2243 2224 8 1 19 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 58 60
        136 1 19 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 57 60
        128 1 29 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 58 59
        128 1 19 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 57 59
        136 1 39 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1569 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2243_2243 :
    rowColumnCheck integerGrams directData pair2243 2243 = true := by
  apply row_decoded_column integerGrams directData pair2243 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2243 pair2243
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2243 pair2243
      59 60 59 60 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2243.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2243 pair2243
        2243 2243 8 1 19 19 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2243 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 60 60
        0 0 59 60 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 59 60
        8 1 29 29 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 60 59
        8 1 39 39 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 59 59
        0 0 60 59 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4079 (by decide +kernel))
  · exact scalar065_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
