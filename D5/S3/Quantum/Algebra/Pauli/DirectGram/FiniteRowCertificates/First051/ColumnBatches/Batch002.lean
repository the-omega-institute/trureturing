/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch002.coefficient_2143_0012
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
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

theorem coefficient_2143_0012 :
    rowColumnCheck integerGrams directData pair2143 12 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0012
      51 52 0 12 0
      0 0 0 0
      pair_query2143.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0012
        2143 12 64 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 12 52
        21 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3417 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 0 52
        85 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 12 51
        85 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3484 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 0 51
        21 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_0079 :
    rowColumnCheck integerGrams directData pair2143 79 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0079
      51 52 1 13 0
      0 0 0 0
      pair_query2143.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0079
        2143 79 64 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 13 52
        29 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3418 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 13 1 52
        93 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3430 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 13 51
        93 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3485 ordered_query0922
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 1 51
        29 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_0145 :
    rowColumnCheck integerGrams directData pair2143 145 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0145
      51 52 2 14 0
      0 0 0 0
      pair_query2143.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0145
        2143 145 64 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 14 52
        157 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3419 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 2 52
        221 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 14 51
        221 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 2 51
        157 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_0210 :
    rowColumnCheck integerGrams directData pair2143 210 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0210
      51 52 3 15 0
      0 0 0 0
      pair_query2143.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0210
        2143 210 64 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 15 52
        149 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 3 52
        213 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 15 51
        213 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3487 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 3 51
        149 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_0266 :
    rowColumnCheck integerGrams directData pair2143 266 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0266
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0266
      51 52 4 8 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2143.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0266
        2143 266 64 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 8 52
        17 1 14 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 4 52
        81 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3425 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 8 51
        81 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3488 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 4 51
        17 1 15 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0604 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2143_0329 :
    rowColumnCheck integerGrams directData pair2143 329 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0329
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0329
      51 52 5 9 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0329
        2143 329 64 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 9 52
        25 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3422 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 9 5 52
        89 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3426 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 9 51
        89 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3489 ordered_query0654
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 5 51
        25 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_0391 :
    rowColumnCheck integerGrams directData pair2143 391 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0391
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0391
      51 52 6 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0391
        2143 391 64 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 10 52
        153 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3423 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 6 52
        217 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3427 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 10 51
        217 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3490 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 6 51
        153 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_0452 :
    rowColumnCheck integerGrams directData pair2143 452 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0452
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0452
      51 52 7 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0452
        2143 452 64 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 11 52
        145 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3424 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 7 52
        209 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3428 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 11 51
        209 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3491 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 7 51
        145 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3495 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_0958 :
    rowColumnCheck integerGrams directData pair2143 958 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair0958
      51 52 16 22 0
      0 0 0 0
      pair_query2143.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair0958
        2143 958 64 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 22 52
        23 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3433 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 16 52
        87 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3439 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 22 51
        87 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3500 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 16 51
        23 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_1151 :
    rowColumnCheck integerGrams directData pair2143 1151 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1151
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1151
      51 52 20 21 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1151
        2143 1151 64 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 21 52
        19 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3437 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 20 52
        83 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3438 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 21 51
        83 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3504 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 20 51
        19 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_1294 :
    rowColumnCheck integerGrams directData pair2143 1294 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1294
      51 52 23 29 0
      0 0 0 0
      pair_query2143.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1294
        2143 1294 64 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 29 52
        55 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 23 52
        119 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 29 51
        119 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 23 51
        55 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_1459 :
    rowColumnCheck integerGrams directData pair2143 1459 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1459
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1459
      51 52 27 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1459
        2143 1459 64 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 28 52
        51 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3444 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 27 52
        115 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3445 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 28 51
        115 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3511 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 27 51
        51 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_1581 :
    rowColumnCheck integerGrams directData pair2143 1581 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1581
      51 52 30 36 0
      0 0 0 0
      pair_query2143.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1581
        2143 1581 64 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 36 52
        53 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 36 30 52
        117 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3453 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 36 51
        117 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3514 ordered_query2463
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 30 51
        53 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3520 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_1718 :
    rowColumnCheck integerGrams directData pair2143 1718 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1718
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1718
      51 52 34 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2143.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1718
        2143 1718 64 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 35 52
        49 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3451 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 34 52
        113 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3452 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 35 51
        113 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3518 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 34 51
        49 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2143_1819 :
    rowColumnCheck integerGrams directData pair2143 1819 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1819
      51 52 37 43 0
      0 0 0 0
      pair_query2143.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1819
        2143 1819 64 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 43 52
        20 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 43 37 52
        84 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3460 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 43 51
        84 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3521 ordered_query2932
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 37 51
        20 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_1928 :
    rowColumnCheck integerGrams directData pair2143 1928 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1928
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair1928
      51 52 41 42 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2143.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair1928
        2143 1928 64 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 42 52
        16 1 24 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 41 52
        80 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3459 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 42 51
        80 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3525 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 41 51
        16 1 25 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1034 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2143_2074 :
    rowColumnCheck integerGrams directData pair2143 2074 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair2074
      51 52 47 53 0
      0 0 0 0
      pair_query2143.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair2074
        2143 2074 64 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 53 52
        4 1 18 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 47 52
        68 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 53 51
        68 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 47 51
        4 1 28 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_2143 :
    rowColumnCheck integerGrams directData pair2143 2143 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2143
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair2143
      51 52 51 52 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2143.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair2143
        2143 2143 64 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 52 52
        0 0 51 52 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 51 52
        64 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 52 51
        64 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 51 51
        0 0 52 51 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3535 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2143_2229 :
    rowColumnCheck integerGrams directData pair2143 2229 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair2229
      51 52 57 63 0
      0 0 0 0
      pair_query2143.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair2229
        2143 2229 64 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 63 52
        5 2 21 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 57 52
        69 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3480 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 63 51
        69 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 57 51
        5 2 22 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3547 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2143_2258 :
    rowColumnCheck integerGrams directData pair2143 2258 = true := by
  apply row_decoded_column integerGrams directData pair2143 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2258
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2143 pair2258
      51 52 61 62 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2143.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2143 pair2258
        2143 2258 64 1 18 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 62 52
        1 1 24 35 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 61 52
        65 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3479 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 62 51
        65 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3545 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 61 51
        1 1 25 34 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1034 (by decide +kernel))
  · exact scalar065_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
