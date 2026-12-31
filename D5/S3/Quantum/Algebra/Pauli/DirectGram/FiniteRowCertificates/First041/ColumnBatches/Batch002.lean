/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch002.coefficient_1927_2277
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Entries041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Entries041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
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

theorem coefficient_1927_2277 :
    rowColumnCheck integerGrams directData pair1927 2277 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair2277
      41 41 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair2277
        1927 2277 0 0 41 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2813 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 66 66 41
        53 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2813 ordered_query4463
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1928_0012 :
    rowColumnCheck integerGrams directData pair1928 12 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0012
      41 42 0 12 0
      0 0 0 0
      pair_query1928.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0012
        1928 12 64 1 17 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 12 42
        5 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2747 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 0 42
        69 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 12 41
        69 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 0 41
        5 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_0079 :
    rowColumnCheck integerGrams directData pair1928 79 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0079
      41 42 1 13 0
      0 0 0 0
      pair_query1928.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0079
        1928 79 64 1 17 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 13 42
        13 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2748 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 13 1 42
        77 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2760 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 13 41
        77 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0912
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 1 41
        13 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_0145 :
    rowColumnCheck integerGrams directData pair1928 145 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0145
      41 42 2 14 0
      0 0 0 0
      pair_query1928.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0145
        1928 145 64 1 17 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 14 42
        141 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2749 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 2 42
        205 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2761 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 14 41
        205 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 2 41
        141 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_0210 :
    rowColumnCheck integerGrams directData pair1928 210 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0210
      41 42 3 15 0
      0 0 0 0
      pair_query1928.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0210
        1928 210 64 1 17 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 15 42
        133 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 15 3 42
        197 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2762 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 15 41
        197 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query1046
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 3 41
        133 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_0266 :
    rowColumnCheck integerGrams directData pair1928 266 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0266
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0266
      41 42 4 8 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1928.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0266
        1928 266 64 1 17 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 8 42
        1 1 14 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2751 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 4 42
        65 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2755 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 8 41
        65 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 4 41
        1 1 15 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0604 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1928_0329 :
    rowColumnCheck integerGrams directData pair1928 329 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0329
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0329
      41 42 5 9 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0329
        1928 329 64 1 17 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 9 42
        9 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2752 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 9 5 42
        73 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2756 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 9 41
        73 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2819 ordered_query0644
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 5 41
        9 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_0391 :
    rowColumnCheck integerGrams directData pair1928 391 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0391
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0391
      41 42 6 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0391
        1928 391 64 1 17 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 10 42
        137 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2753 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 6 42
        201 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2757 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 10 41
        201 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2820 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 6 41
        137 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_0452 :
    rowColumnCheck integerGrams directData pair1928 452 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0452
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0452
      41 42 7 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0452
        1928 452 64 1 17 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 11 42
        129 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2754 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 11 7 42
        193 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2758 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 11 41
        193 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2821 ordered_query0778
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 7 41
        129 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_0958 :
    rowColumnCheck integerGrams directData pair1928 958 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair0958
      41 42 16 22 0
      0 0 0 0
      pair_query1928.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair0958
        1928 958 64 1 17 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 22 42
        7 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 16 42
        71 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 22 41
        71 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2830 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 16 41
        7 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_1151 :
    rowColumnCheck integerGrams directData pair1928 1151 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1151
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1151
      41 42 20 21 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1151
        1928 1151 64 1 17 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 21 42
        3 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2767 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 20 42
        67 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2768 ordered_query1382
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 20 21 41
        67 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2834 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 20 41
        3 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2835 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_1294 :
    rowColumnCheck integerGrams directData pair1928 1294 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1294
      41 42 23 29 0
      0 0 0 0
      pair_query1928.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1294
        1928 1294 64 1 17 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 29 42
        39 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2770 ordered_query1985
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 23 42
        103 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2776 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 29 41
        103 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2837 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 29 23 41
        39 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2843 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_1459 :
    rowColumnCheck integerGrams directData pair1928 1459 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1459
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1459
      41 42 27 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1459
        1928 1459 64 1 17 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 28 42
        35 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2774 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 28 27 42
        99 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2775 ordered_query1851
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 27 28 41
        99 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2841 ordered_query1917
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 27 41
        35 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2842 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_1581 :
    rowColumnCheck integerGrams directData pair1928 1581 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1581
      41 42 30 36 0
      0 0 0 0
      pair_query1928.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1581
        1928 1581 64 1 17 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 36 42
        37 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2777 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 30 42
        101 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2783 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 36 41
        101 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2844 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 30 41
        37 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_1718 :
    rowColumnCheck integerGrams directData pair1928 1718 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1718
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1718
      41 42 34 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1928.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1718
        1928 1718 64 1 17 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 35 42
        33 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2781 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 35 34 42
        97 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2782 ordered_query2320
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 34 35 41
        97 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2848 ordered_query2386
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 34 41
        33 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2849 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1928_1819 :
    rowColumnCheck integerGrams directData pair1928 1819 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1819
      41 42 37 43 0
      0 0 0 0
      pair_query1928.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1819
        1928 1819 64 1 17 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 43 42
        4 1 17 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 37 42
        68 1 27 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 43 41
        68 1 17 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 37 41
        4 1 27 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_1928 :
    rowColumnCheck integerGrams directData pair1928 1928 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair1928
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair1928
      41 42 41 42 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1928.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair1928
        1928 1928 64 1 17 17 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 42 42
        0 0 41 42 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 41 42
        64 1 37 37 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 42 41
        64 1 27 27 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 41 41
        0 0 42 41 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2855 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1928_2074 :
    rowColumnCheck integerGrams directData pair1928 2074 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair2074
      41 42 47 53 0
      0 0 0 0
      pair_query1928.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair2074
        1928 2074 64 1 17 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 47 53 42
        20 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2794 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 53 47 42
        84 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2800 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 53 41
        84 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query3592
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 47 41
        20 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2867 ordered_query3190
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1928_2143 :
    rowColumnCheck integerGrams directData pair1928 2143 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair2143
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair2143
      41 42 51 52 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1928.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair2143
        1928 2143 64 1 17 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 52 42
        16 1 34 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 52 51 42
        80 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2799 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 52 41
        80 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2865 ordered_query3525
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 51 41
        16 1 35 24 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1424 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1928_2229 :
    rowColumnCheck integerGrams directData pair1928 2229 = true := by
  apply row_decoded_column integerGrams directData pair1928 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1928 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1928 pair2229
      41 42 57 63 0
      0 0 0 0
      pair_query1928.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1928 pair2229
        1928 2229 64 1 17 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1928 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 57 63 42
        21 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2804 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 57 42
        85 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2810 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 63 41
        85 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 57 41
        21 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3860
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
