/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch015.coefficient_0967_0967
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0967_0967 :
    rowColumnCheck integerGrams directData pair0967 967 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair0967
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair0967
      16 31 16 31 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0967.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair0967
        967 967 42 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 31 31
        0 0 16 31 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 16 31
        42 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 31 16
        42 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 16 16
        0 0 31 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2108 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2093 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0967_1016 :
    rowColumnCheck integerGrams directData pair0967 1016 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair1016
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair1016
      16 31 17 30 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0967.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair1016
        967 1016 42 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 30 31
        8 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 17 31
        34 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 30 16
        34 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2094 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 17 16
        8 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0967_1068 :
    rowColumnCheck integerGrams directData pair0967 1068 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair1068
    1068 pair_query1068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair1068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair1068
      16 31 18 33 0
      0 0 0 0
      pair_query0967.permutations pair_query1068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair1068
        967 1068 42 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query1068
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 33 31
        136 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 18 31
        162 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 33 16
        162 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2095 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 18 16
        136 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0967_1115 :
    rowColumnCheck integerGrams directData pair0967 1115 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair1115
    1115 pair_query1115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair1115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair1115
      16 31 19 32 0
      0 0 0 0
      pair_query0967.permutations pair_query1115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair1115
        967 1115 42 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query1115
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 32 31
        128 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 19 31
        170 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 32 16
        170 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 19 16
        128 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0967_1850 :
    rowColumnCheck integerGrams directData pair0967 1850 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair1850
    1850 pair_query1850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair1850
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair1850
      16 31 38 45 0
      0 0 0 0
      pair_query0967.permutations pair_query1850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair1850
        967 1850 42 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query1850
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 38 45 31
        11 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1110 ordered_query3046
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 38 31
        33 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2577
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 38 45 16
        33 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2115 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 45 38 16
        11 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2122 ordered_query2562
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0967_2095 :
    rowColumnCheck integerGrams directData pair0967 2095 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair2095
    2095 pair_query2095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair2095
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair2095
      16 31 48 55 0
      0 0 0 0
      pair_query0967.permutations pair_query2095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair2095
        967 2095 42 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query2095
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 48 55 31
        27 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1120 ordered_query3716
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 48 31
        49 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query3247
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 48 55 16
        49 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2125 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 55 48 16
        27 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2132 ordered_query3232
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0967_2240 :
    rowColumnCheck integerGrams directData pair0967 2240 = true := by
  apply row_decoded_column integerGrams directData pair0967 pair2240
    2240 pair_query2240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0967 pair2240
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0967 pair2240
      16 31 58 65 0
      0 0 0 0
      pair_query0967.permutations pair_query2240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0967 pair2240
        967 2240 42 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0967 pair_query2240
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 65 31
        26 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query4386
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 58 31
        48 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query3917
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 58 65 16
        48 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2135 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 65 58 16
        26 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2142 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0025 :
    rowColumnCheck integerGrams directData pair0968 25 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0025
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0025
      16 32 0 25 0
      0 0 0 0
      pair_query0968.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0025
        968 25 170 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 25 32
        2 1 10 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 0 32
        168 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 25 16
        168 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2144 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 0 16
        2 1 32 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0092 :
    rowColumnCheck integerGrams directData pair0968 92 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0092
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0092
      16 32 1 26 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0968.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0092
        968 92 170 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 26 32
        10 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 1 32
        160 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 26 16
        160 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2145 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 1 16
        10 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0968_0154 :
    rowColumnCheck integerGrams directData pair0968 154 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0154
      16 32 2 23 0
      0 0 0 0
      pair_query0968.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0154
        968 154 170 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 23 32
        138 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 2 32
        32 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 23 16
        32 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2146 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 2 16
        138 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0219 :
    rowColumnCheck integerGrams directData pair0968 219 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0219
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0219
      16 32 3 24 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0968.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0219
        968 219 170 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 24 32
        130 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1075 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 3 32
        40 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1096 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 24 16
        40 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2147 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 3 16
        130 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2168 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0968_0408 :
    rowColumnCheck integerGrams directData pair0968 408 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0408
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0408
      16 32 6 27 0
      0 0 0 0
      pair_query0968.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0408
        968 408 170 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 6 27 32
        142 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1078 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 6 32
        36 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 27 16
        36 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2150 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 6 16
        142 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query0418
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0643 :
    rowColumnCheck integerGrams directData pair0968 643 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0643
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0643
      16 32 10 28 0
      0 0 0 0
      pair_query0968.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0643
        968 643 170 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 28 32
        206 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1082 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 10 32
        100 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 28 16
        100 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2154 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 10 16
        206 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0862 :
    rowColumnCheck integerGrams directData pair0968 862 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0862
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0862
      16 32 14 29 0
      0 0 0 0
      pair_query0968.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0862
        968 862 170 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 29 32
        202 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1086 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 14 32
        96 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 29 16
        96 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2158 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 14 16
        202 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2173 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_0968 :
    rowColumnCheck integerGrams directData pair0968 968 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair0968
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair0968
      16 32 16 32 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0968.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair0968
        968 968 170 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 32 32
        0 0 16 32 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 16 32
        170 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 32 16
        170 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 16 16
        0 0 32 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2160 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0968_1019 :
    rowColumnCheck integerGrams directData pair0968 1019 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair1019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair1019
      16 32 17 33 0
      0 0 0 0
      pair_query0968.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair1019
        968 1019 170 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 33 32
        8 1 4 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 17 32
        162 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 33 16
        162 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 17 16
        8 1 26 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_1065 :
    rowColumnCheck integerGrams directData pair0968 1065 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair1065
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair1065
      16 32 18 30 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0968.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair1065
        968 1065 170 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 30 32
        136 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 18 32
        34 1 20 22 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 30 16
        34 1 32 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2162 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 18 16
        136 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0968_1114 :
    rowColumnCheck integerGrams directData pair0968 1114 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair1114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair1114
      16 32 19 31 0
      0 0 0 0
      pair_query0968.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair1114
        968 1114 170 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 31 32
        128 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 19 32
        42 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 31 16
        42 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 19 16
        128 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_1878 :
    rowColumnCheck integerGrams directData pair0968 1878 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair1878
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair1878
      16 32 39 45 0
      0 0 0 0
      pair_query0968.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair1878
        968 1878 170 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 39 45 32
        139 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1111 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 39 32
        33 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2645
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 39 45 16
        33 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2183 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 39 16
        139 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2629
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
