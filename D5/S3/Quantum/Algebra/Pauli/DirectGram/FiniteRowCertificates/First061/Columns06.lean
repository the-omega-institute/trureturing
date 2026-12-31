/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/Columns06
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2258_0329 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/Columns06.coefficient_2258_0329
   digest: Exact coefficient_2258_0329 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2258_0329 :
    rowColumnCheck integerGrams directData pair2258 329 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair0329
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair0329
      61 62 5 9 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair0329
        2258 329 64 1 19 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 9 62
        24 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4092 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 5 62
        88 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4096 ordered_query0397
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 5 9 61
        88 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4159 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 5 61
        24 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_0391 :
    rowColumnCheck integerGrams directData pair2258 391 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair0391
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair0391
      61 62 6 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair0391
        2258 391 64 1 19 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 10 62
        152 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4093 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 6 62
        216 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4097 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 10 61
        216 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4160 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 6 61
        152 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_0452 :
    rowColumnCheck integerGrams directData pair2258 452 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair0452
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair0452
      61 62 7 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair0452
        2258 452 64 1 19 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 11 62
        144 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4094 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 7 62
        208 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4098 ordered_query0531
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 7 11 61
        208 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4161 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 7 61
        144 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_0958 :
    rowColumnCheck integerGrams directData pair2258 958 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair0958
      61 62 16 22 0
      0 0 0 0
      pair_query2258.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair0958
        2258 958 64 1 19 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 22 62
        22 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 16 62
        86 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 22 61
        86 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 16 61
        22 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2258_1151 :
    rowColumnCheck integerGrams directData pair2258 1151 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1151
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1151
      61 62 20 21 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1151
        2258 1151 64 1 19 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 21 62
        18 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4107 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 20 62
        82 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4108 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 21 61
        82 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4174 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 20 61
        18 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4175 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_1294 :
    rowColumnCheck integerGrams directData pair2258 1294 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1294
      61 62 23 29 0
      0 0 0 0
      pair_query2258.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1294
        2258 1294 64 1 19 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 29 62
        54 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 23 62
        118 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 29 61
        118 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 23 61
        54 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2258_1459 :
    rowColumnCheck integerGrams directData pair2258 1459 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1459
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1459
      61 62 27 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1459
        2258 1459 64 1 19 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 28 62
        50 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4114 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 27 62
        114 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4115 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 28 61
        114 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4181 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 27 61
        50 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_1581 :
    rowColumnCheck integerGrams directData pair2258 1581 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1581
      61 62 30 36 0
      0 0 0 0
      pair_query2258.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1581
        2258 1581 64 1 19 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 36 62
        52 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 30 62
        116 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 36 61
        116 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 30 61
        52 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2258_1718 :
    rowColumnCheck integerGrams directData pair2258 1718 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1718
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1718
      61 62 34 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2258.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1718
        2258 1718 64 1 19 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 35 62
        48 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4121 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 34 62
        112 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4122 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 35 61
        112 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 34 61
        48 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2258_1819 :
    rowColumnCheck integerGrams directData pair2258 1819 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1819
      61 62 37 43 0
      0 0 0 0
      pair_query2258.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1819
        2258 1819 64 1 19 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 43 62
        21 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 37 62
        85 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 43 61
        85 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 37 61
        21 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4197 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2258_1928 :
    rowColumnCheck integerGrams directData pair2258 1928 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair1928
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair1928
      61 62 41 42 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2258.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair1928
        2258 1928 64 1 19 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 42 62
        17 1 34 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 41 62
        81 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 42 61
        81 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4195 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 41 61
        17 1 35 24 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2258_2074 :
    rowColumnCheck integerGrams directData pair2258 2074 = true := by
  apply row_decoded_column integerGrams directData pair2258 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2258 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2258 pair2074
      61 62 47 53 0
      0 0 0 0
      pair_query2258.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2258 pair2074
        2258 2074 64 1 19 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2258 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 53 62
        5 2 25 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 47 62
        69 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4140 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 53 61
        69 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 47 61
        5 2 26 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
