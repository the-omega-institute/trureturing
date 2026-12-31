/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch024
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch024.coefficient_0163_0762
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0163_0762 :
    rowColumnCheck integerGrams directData pair0163 762 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0762
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0762
      2 32 12 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0762
        163 762 32 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 36 32
        200 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 12 32
        232 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 36 2
        232 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 12 2
        200 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_0959 :
    rowColumnCheck integerGrams directData pair0163 959 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0959
      2 32 16 23 0
      0 0 0 0
      pair_query0163.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0959
        163 959 32 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 23 32
        138 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 16 32
        170 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 23 2
        170 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 16 2
        138 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1010 :
    rowColumnCheck integerGrams directData pair0163 1010 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1010
      2 32 17 24 0
      0 0 0 0
      pair_query0163.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1010
        163 1010 32 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 24 32
        130 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 17 32
        162 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 24 2
        162 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 17 2
        130 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1060 :
    rowColumnCheck integerGrams directData pair0163 1060 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1060
      2 32 18 25 0
      0 0 0 0
      pair_query0163.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1060
        163 1060 32 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 25 32
        2 1 2 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 18 32
        34 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 25 2
        34 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 18 2
        2 1 32 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1109 :
    rowColumnCheck integerGrams directData pair0163 1109 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1109
      2 32 19 26 0
      0 0 0 0
      pair_query0163.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1109
        163 1109 32 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 26 32
        10 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 19 32
        42 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 26 2
        42 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 19 2
        10 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1157 :
    rowColumnCheck integerGrams directData pair0163 1157 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1157
      2 32 20 27 0
      0 0 0 0
      pair_query0163.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1157
        163 1157 32 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 27 32
        142 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 20 32
        174 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 27 2
        174 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2164 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 20 2
        142 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1204 :
    rowColumnCheck integerGrams directData pair0163 1204 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1204
      2 32 21 28 0
      0 0 0 0
      pair_query0163.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1204
        163 1204 32 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 28 32
        206 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 21 32
        238 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 28 2
        238 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2165 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 21 2
        206 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1250 :
    rowColumnCheck integerGrams directData pair0163 1250 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1250
      2 32 22 29 0
      0 0 0 0
      pair_query0163.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1250
        163 1250 32 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 29 32
        202 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 22 32
        234 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query1506
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 22 29 2
        234 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2166 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 22 2
        202 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2173 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1822 :
    rowColumnCheck integerGrams directData pair0163 1822 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1822
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1822
      2 32 37 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1822
        163 1822 32 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 46 32
        137 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 37 32
        169 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 46 2
        169 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 37 2
        137 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2190 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2003 :
    rowColumnCheck integerGrams directData pair0163 2003 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2003
      2 32 44 45 0
      0 0 0 0
      pair_query0163.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2003
        163 2003 32 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 45 32
        139 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 44 32
        171 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2980
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 44 45 2
        171 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2188 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 44 2
        139 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_2077 :
    rowColumnCheck integerGrams directData pair0163 2077 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2077
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2077
      2 32 47 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2077
        163 2077 32 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 56 32
        153 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 47 32
        185 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 56 2
        185 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 47 2
        153 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2188 :
    rowColumnCheck integerGrams directData pair0163 2188 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2188
      2 32 54 55 0
      0 0 0 0
      pair_query0163.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2188
        163 2188 32 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 55 32
        155 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 54 32
        187 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3650
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 54 55 2
        187 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2198 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 54 2
        155 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_2232 :
    rowColumnCheck integerGrams directData pair0163 2232 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2232
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2232
      2 32 57 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2232
        163 2232 32 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 66 32
        152 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 57 32
        184 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 66 2
        184 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 57 2
        152 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2210 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2273 :
    rowColumnCheck integerGrams directData pair0163 2273 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2273
      2 32 64 65 0
      0 0 0 0
      pair_query0163.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2273
        163 2273 32 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 65 32
        154 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 64 32
        186 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query4320
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 64 65 2
        186 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2208 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 64 2
        154 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0031 :
    rowColumnCheck integerGrams directData pair0164 31 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0031
    31 pair_query0031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0031
      2 33 0 31 0
      0 0 0 0
      pair_query0164.permutations pair_query0031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0031
        164 31 40 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0031
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 31 33
        136 1 10 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 0 33
        160 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 31 2
        160 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 0 2
        136 1 36 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0096 :
    rowColumnCheck integerGrams directData pair0164 96 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0096
    96 pair_query0096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0096
      2 33 1 30 0
      0 0 0 0
      pair_query0164.permutations pair_query0096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0096
        164 96 40 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 30 33
        128 1 20 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 1 33
        168 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 30 2
        168 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 1 2
        128 1 16 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0164 :
    rowColumnCheck integerGrams directData pair0164 164 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0164
    164 pair_query0164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0164
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0164
      2 33 2 33 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0164.permutations pair_query0164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0164
        164 164 40 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0164
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 33 33
        0 0 2 33 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 2 33
        40 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 33 2
        40 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 2 2
        0 0 33 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2213 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0164_0227 :
    rowColumnCheck integerGrams directData pair0164 227 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0227
    227 pair_query0227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0227
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0227
      2 33 3 32 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0164.permutations pair_query0227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0227
        164 227 40 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0227
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 32 33
        8 1 20 26 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 3 33
        32 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 32 2
        32 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 3 2
        8 1 36 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0164_0354 :
    rowColumnCheck integerGrams directData pair0164 354 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0354
    354 pair_query0354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0354
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0354
      2 33 5 34 0
      0 0 0 0
      pair_query0164.permutations pair_query0354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0354
        164 354 40 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0354
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 34 33
        132 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 5 33
        172 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 34 2
        172 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 5 2
        132 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
