/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch002.coefficient_1843_2277
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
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

theorem coefficient_1843_2277 :
    rowColumnCheck integerGrams directData pair1843 2277 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair2277
      38 38 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair2277
        1843 2277 0 0 38 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 66 66 38
        57 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2612 ordered_query4460
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1844_0003 :
    rowColumnCheck integerGrams directData pair1844 3 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0003
      38 39 0 3 0
      0 0 0 0
      pair_query1844.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0003
        1844 3 128 1 17 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 3 39
        9 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 0 39
        137 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 3 38
        137 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2613 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 0 38
        9 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2616 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_0068 :
    rowColumnCheck integerGrams directData pair1844 68 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0068
      38 39 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1844.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0068
        1844 68 128 1 17 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 2 39
        1 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 1 39
        129 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2548 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 2 38
        129 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2614 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 1 38
        1 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2615 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1844_0265 :
    rowColumnCheck integerGrams directData pair1844 265 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0265
      38 39 4 7 0
      0 0 0 0
      pair_query1844.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0265
        1844 265 128 1 17 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 7 39
        13 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 4 39
        141 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 7 38
        141 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 4 38
        13 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2620 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_0326 :
    rowColumnCheck integerGrams directData pair1844 326 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0326
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0326
      38 39 5 6 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0326
        1844 326 128 1 17 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 6 39
        5 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 5 39
        133 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2552 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 6 38
        133 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2618 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 5 38
        5 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_0511 :
    rowColumnCheck integerGrams directData pair1844 511 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0511
      38 39 8 11 0
      0 0 0 0
      pair_query1844.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0511
        1844 511 128 1 17 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 11 39
        77 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 8 39
        205 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 11 38
        205 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 8 38
        77 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2624 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_0568 :
    rowColumnCheck integerGrams directData pair1844 568 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0568
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0568
      38 39 9 10 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0568
        1844 568 128 1 17 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 10 39
        69 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 9 39
        197 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2556 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 10 38
        197 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2622 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 9 38
        69 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2623 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_0741 :
    rowColumnCheck integerGrams directData pair1844 741 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0741
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0741
      38 39 12 15 0
      0 0 0 0
      pair_query1844.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0741
        1844 741 128 1 17 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 15 39
        73 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 12 39
        201 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 15 38
        201 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 12 38
        73 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_0794 :
    rowColumnCheck integerGrams directData pair1844 794 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0794
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0794
      38 39 13 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0794
        1844 794 128 1 17 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 14 39
        65 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 13 39
        193 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2560 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 14 38
        193 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2626 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 13 38
        65 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2627 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_0955 :
    rowColumnCheck integerGrams directData pair1844 955 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair0955
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair0955
      38 39 16 19 0
      0 0 0 0
      pair_query1844.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair0955
        1844 955 128 1 17 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 19 39
        11 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query1312
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 16 39
        139 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 19 38
        139 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2629 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 19 16 38
        11 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2632 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_1004 :
    rowColumnCheck integerGrams directData pair1844 1004 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1004
      38 39 17 18 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1004
        1844 1004 128 1 17 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 18 39
        3 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 17 39
        131 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2564 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 18 38
        131 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2630 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 17 38
        3 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2631 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_1291 :
    rowColumnCheck integerGrams directData pair1844 1291 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1291
      38 39 23 26 0
      0 0 0 0
      pair_query1844.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1291
        1844 1291 128 1 17 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 26 39
        43 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query1781
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 23 39
        171 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 26 38
        171 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 26 23 38
        43 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2639 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_1333 :
    rowColumnCheck integerGrams directData pair1844 1333 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1333
      38 39 24 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1333
        1844 1333 128 1 17 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 25 39
        35 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 24 39
        163 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2571 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 25 38
        163 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2637 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 24 38
        35 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2638 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_1578 :
    rowColumnCheck integerGrams directData pair1844 1578 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1578
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1578
      38 39 30 33 0
      0 0 0 0
      pair_query1844.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1578
        1844 1578 128 1 17 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 30 33 39
        41 3 8 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2576 ordered_query2250
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 30 39
        169 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 33 38
        169 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2643 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 33 30 38
        41 3 9 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2646 ordered_query2048
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_1613 :
    rowColumnCheck integerGrams directData pair1844 1613 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1613
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1613
      38 39 31 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1844.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1613
        1844 1613 128 1 17 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 32 39
        33 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 32 31 39
        161 3 10 4 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2578 ordered_query2116
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 31 32 38
        161 3 9 3 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2644 ordered_query2182
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 31 38
        33 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2645 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1844_1816 :
    rowColumnCheck integerGrams directData pair1844 1816 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1816
      38 39 37 40 0
      0 0 0 0
      pair_query1844.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1816
        1844 1816 128 1 17 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 40 39
        8 1 17 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 37 39
        136 1 27 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 40 38
        136 1 17 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 37 38
        8 1 27 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_1844 :
    rowColumnCheck integerGrams directData pair1844 1844 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair1844
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair1844
      38 39 38 39 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1844.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair1844
        1844 1844 128 1 17 17 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 39 39
        0 0 38 39 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 38 39
        128 1 37 37 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 39 38
        128 1 27 27 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 38 38
        0 0 39 38 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2651 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1844_2071 :
    rowColumnCheck integerGrams directData pair1844 2071 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair2071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair2071
      38 39 47 50 0
      0 0 0 0
      pair_query1844.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair2071
        1844 2071 128 1 17 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 50 39
        24 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2593 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 47 39
        152 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 50 38
        152 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 47 38
        24 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2663 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1844_2089 :
    rowColumnCheck integerGrams directData pair1844 2089 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair2089
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair2089
      38 39 48 49 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1844.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair2089
        1844 2089 128 1 17 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 49 39
        16 1 31 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 48 39
        144 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 49 38
        144 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2661 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 48 38
        16 1 32 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1301 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1844_2226 :
    rowColumnCheck integerGrams directData pair1844 2226 = true := by
  apply row_decoded_column integerGrams directData pair1844 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1844 pair2226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1844 pair2226
      38 39 57 60 0
      0 0 0 0
      pair_query1844.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1844 pair2226
        1844 2226 128 1 17 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1844 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 57 60 39
        25 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2603 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 57 39
        153 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 60 38
        153 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 57 38
        25 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query3857
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
