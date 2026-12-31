/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/Columns07
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1613_2089 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/Columns07.coefficient_1613_2089
   digest: Exact coefficient_1613_2089 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1613_2089 :
    rowColumnCheck integerGrams directData pair1613 2089 = true := by
  apply row_decoded_column integerGrams directData pair1613 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1613 pair2089
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1613 pair2089
      31 32 48 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1613.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1613 pair2089
        1613 2089 128 1 16 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1613 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 48 49 32
        49 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2125 ordered_query3315
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 49 48 32
        177 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2126 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 49 31
        177 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3314
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 49 48 31
        49 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2193 ordered_query3247
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1613_2226 :
    rowColumnCheck integerGrams directData pair1613 2226 = true := by
  apply row_decoded_column integerGrams directData pair1613 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1613 pair2226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1613 pair2226
      31 32 57 60 0
      0 0 0 0
      pair_query1613.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1613 pair2226
        1613 2226 128 1 16 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1613 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 57 60 32
        56 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2134 ordered_query4052
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 60 57 32
        184 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2137 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 60 31
        184 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query4051
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 60 57 31
        56 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2204 ordered_query3850
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1613_2234 :
    rowColumnCheck integerGrams directData pair1613 2234 = true := by
  apply row_decoded_column integerGrams directData pair1613 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1613 pair2234
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1613 pair2234
      31 32 58 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1613.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1613 pair2234
        1613 2234 128 1 16 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1613 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 58 59 32
        48 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2135 ordered_query3985
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 59 58 32
        176 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2136 ordered_query3918
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 58 59 31
        176 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2202 ordered_query3984
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 59 58 31
        48 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2203 ordered_query3917
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1614_0002 :
    rowColumnCheck integerGrams directData pair1614 2 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0002
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0002
      31 33 0 2 0
      0 0 0 0
      pair_query1614.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0002
        1614 2 136 1 16 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 2 33
        40 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2077 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 2 0 33
        160 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2079 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 2 31
        160 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query0165
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 0 31
        40 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1614_0069 :
    rowColumnCheck integerGrams directData pair1614 69 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0069
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0069
      31 33 1 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1614.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0069
        1614 69 136 1 16 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 3 33
        32 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2078 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 1 33
        168 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2080 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 3 31
        168 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2212 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 1 31
        32 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1614_0264 :
    rowColumnCheck integerGrams directData pair1614 264 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0264
      31 33 4 6 0
      0 0 0 0
      pair_query1614.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0264
        1614 264 136 1 16 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 6 33
        44 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 4 33
        164 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 6 31
        164 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2215 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 4 31
        44 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2217 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1614_0327 :
    rowColumnCheck integerGrams directData pair1614 327 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0327
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0327
      31 33 5 7 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1614.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0327
        1614 327 136 1 16 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 7 33
        36 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2082 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 5 33
        172 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2084 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 7 31
        172 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2216 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 5 31
        36 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2218 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1614_0510 :
    rowColumnCheck integerGrams directData pair1614 510 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0510
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0510
      31 33 8 10 0
      0 0 0 0
      pair_query1614.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0510
        1614 510 136 1 16 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 8 10 33
        108 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2085 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 8 33
        228 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2087 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 10 31
        228 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 8 31
        108 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query0567
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1614_0569 :
    rowColumnCheck integerGrams directData pair1614 569 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0569
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0569
      31 33 9 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1614.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0569
        1614 569 136 1 16 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 9 11 33
        100 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2086 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 9 33
        236 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2088 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 11 31
        236 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2220 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 9 31
        100 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2222 ordered_query0634
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1614_0740 :
    rowColumnCheck integerGrams directData pair1614 740 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0740
      31 33 12 14 0
      0 0 0 0
      pair_query1614.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0740
        1614 740 136 1 16 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 14 33
        104 3 8 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2089 ordered_query0971
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 12 33
        224 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2091 ordered_query0837
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 12 14 31
        224 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2223 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 14 12 31
        104 3 10 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2225 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1614_0795 :
    rowColumnCheck integerGrams directData pair1614 795 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0795
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0795
      31 33 13 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1614.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0795
        1614 795 136 1 16 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 15 33
        96 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2090 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 13 33
        232 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2092 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 15 31
        232 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2224 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 13 31
        96 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2226 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1614_0954 :
    rowColumnCheck integerGrams directData pair1614 954 = true := by
  apply row_decoded_column integerGrams directData pair1614 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1614 pair0954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1614 pair0954
      31 33 16 18 0
      0 0 0 0
      pair_query1614.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1614 pair0954
        1614 954 136 1 16 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1614 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 18 33
        42 2 25 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 16 33
        162 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2095 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 18 31
        162 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 16 31
        42 2 27 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2229 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
