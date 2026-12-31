/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch004.coefficient_1845_2235
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1845_2235 :
    rowColumnCheck integerGrams directData pair1845 2235 = true := by
  apply row_decoded_column integerGrams directData pair1845 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1845 pair2235
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1845 pair2235
      38 40 58 60 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1845.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1845 pair2235
        1845 2235 136 1 17 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1845 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 60 40
        17 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 58 40
        153 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 60 38
        153 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2738 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 58 38
        17 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1846_0005 :
    rowColumnCheck integerGrams directData pair1846 5 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0005
    5 pair_query0005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0005
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0005
      38 41 0 5 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1846.permutations pair_query0005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0005
        1846 5 12 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0005
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 5 41
        9 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 0 41
        5 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 5 38
        5 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 0 38
        9 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2752 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1846_0070 :
    rowColumnCheck integerGrams directData pair1846 70 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0070
    70 pair_query0070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0070
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0070
      38 41 1 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1846.permutations pair_query0070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0070
        1846 70 12 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0070
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 4 41
        1 1 11 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 1 41
        13 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 4 38
        13 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2748 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 1 38
        1 1 14 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0561 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1846_0138 :
    rowColumnCheck integerGrams directData pair1846 138 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0138
    138 pair_query0138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0138
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0138
      38 41 2 7 0
      0 0 0 0
      pair_query1846.permutations pair_query0138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0138
        1846 138 12 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0138
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 7 41
        129 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 2 41
        141 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 7 38
        141 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2749 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 2 38
        129 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2754 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1846_0201 :
    rowColumnCheck integerGrams directData pair1846 201 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0201
    201 pair_query0201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0201
      38 41 3 6 0
      0 0 0 0
      pair_query1846.permutations pair_query0201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0201
        1846 201 12 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0201
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 6 41
        137 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 3 41
        133 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 6 38
        133 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 3 38
        137 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2753 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1846_0513 :
    rowColumnCheck integerGrams directData pair1846 513 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0513
    513 pair_query0513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0513
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0513
      38 41 8 13 0
      0 0 0 0
      pair_query1846.permutations pair_query0513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0513
        1846 513 12 2 5 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0513
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 13 41
        77 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0912
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 8 41
        65 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 13 38
        65 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 13 8 38
        77 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2760 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1846_0570 :
    rowColumnCheck integerGrams directData pair1846 570 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0570
    570 pair_query0570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0570
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0570
      38 41 9 12 0
      0 0 0 0
      pair_query1846.permutations pair_query0570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0570
        1846 570 12 2 5 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0570
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 12 41
        69 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 9 41
        73 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query0644
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 9 12 38
        73 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2756 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 9 38
        69 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1846_0630 :
    rowColumnCheck integerGrams directData pair1846 630 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0630
    630 pair_query0630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0630
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0630
      38 41 10 15 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1846.permutations pair_query0630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0630
        1846 630 12 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0630
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 15 41
        197 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2556 ordered_query1046
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 10 41
        201 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2561 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 15 38
        201 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2757 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 15 10 38
        197 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2762 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1846_0685 :
    rowColumnCheck integerGrams directData pair1846 685 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair0685
    685 pair_query0685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair0685
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair0685
      38 41 11 14 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1846.permutations pair_query0685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair0685
        1846 685 12 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query0685
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 14 41
        205 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 11 41
        193 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2560 ordered_query0778
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 11 14 38
        193 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2758 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 11 38
        205 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2761 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1846_1006 :
    rowColumnCheck integerGrams directData pair1846 1006 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair1006
    1006 pair_query1006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair1006
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair1006
      38 41 17 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1846.permutations pair_query1006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair1006
        1846 1006 12 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query1006
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 20 41
        3 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 20 17 41
        15 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2566 ordered_query1180
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 17 20 38
        15 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2764 ordered_query1378
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 17 38
        3 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2767 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1846_1335 :
    rowColumnCheck integerGrams directData pair1846 1335 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair1335
    1335 pair_query1335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair1335
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair1335
      38 41 24 27 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1846.permutations pair_query1335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair1335
        1846 1335 12 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query1335
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 27 41
        35 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 27 24 41
        47 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2573 ordered_query1649
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 24 27 38
        47 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2771 ordered_query1847
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 24 38
        35 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2774 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1846_1615 :
    rowColumnCheck integerGrams directData pair1846 1615 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair1615
    1615 pair_query1615.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair1615
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair1615
      38 41 31 34 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1846.permutations pair_query1615.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair1615
        1846 1615 12 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query1615
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 34 41
        33 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 34 31 41
        45 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2580 ordered_query2118
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 31 34 38
        45 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2778 ordered_query2316
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 31 38
        33 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2781 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1846_1846 :
    rowColumnCheck integerGrams directData pair1846 1846 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair1846
    1846 pair_query1846.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair1846
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair1846
      38 41 38 41 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1846.permutations pair_query1846.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair1846
        1846 1846 12 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query1846
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 41 41
        0 0 38 41 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 38 41
        12 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query2587
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 38 41 38
        12 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2785 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 38 38
        0 0 41 38 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2785 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1846_2091 :
    rowColumnCheck integerGrams directData pair1846 2091 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair2091
    2091 pair_query2091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair2091
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair2091
      38 41 48 51 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1846.permutations pair_query2091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair2091
        1846 2091 12 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query2091
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 51 41
        16 1 31 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2594 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 51 48 41
        28 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2597 ordered_query3257
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 48 51 38
        28 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2795 ordered_query3455
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 48 38
        16 1 34 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1381 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1846_2236 :
    rowColumnCheck integerGrams directData pair1846 2236 = true := by
  apply row_decoded_column integerGrams directData pair1846 pair2236
    2236 pair_query2236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1846 pair2236
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1846 pair2236
      38 41 58 61 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1846.permutations pair_query2236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1846 pair2236
        1846 2236 12 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1846 pair_query2236
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 61 41
        17 1 21 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2604 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 61 58 41
        29 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2607 ordered_query3927
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 58 61 38
        29 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2805 ordered_query4125
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 58 38
        17 1 24 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2808 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1847_0009 :
    rowColumnCheck integerGrams directData pair1847 9 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0009
    9 pair_query0009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0009
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0009
      38 42 0 9 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1847.permutations pair_query0009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0009
        1847 9 76 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0009
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 9 42
        9 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 0 42
        69 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 9 38
        69 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 0 38
        9 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1847_0074 :
    rowColumnCheck integerGrams directData pair1847 74 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0074
    74 pair_query0074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0074
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0074
      38 42 1 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1847.permutations pair_query0074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0074
        1847 74 76 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0074
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 8 42
        1 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 1 42
        77 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 8 38
        77 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 1 38
        1 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1847_0142 :
    rowColumnCheck integerGrams directData pair1847 142 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0142
    142 pair_query0142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0142
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0142
      38 42 2 11 0
      0 0 0 0
      pair_query1847.permutations pair_query0142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0142
        1847 142 76 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0142
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 11 42
        129 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 2 42
        205 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 11 38
        205 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 2 38
        129 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1847_0205 :
    rowColumnCheck integerGrams directData pair1847 205 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0205
    205 pair_query0205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0205
      38 42 3 10 0
      0 0 0 0
      pair_query1847.permutations pair_query0205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0205
        1847 205 76 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0205
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 10 42
        137 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 3 42
        197 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2556 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 10 38
        197 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 3 38
        137 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1847_0271 :
    rowColumnCheck integerGrams directData pair1847 271 = true := by
  apply row_decoded_column integerGrams directData pair1847 pair0271
    271 pair_query0271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1847 pair0271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1847 pair0271
      38 42 4 13 0
      0 0 0 0
      pair_query1847.permutations pair_query0271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1847 pair0271
        1847 271 76 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1847 pair_query0271
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 13 42
        13 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 4 42
        65 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 13 38
        65 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 4 38
        13 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
