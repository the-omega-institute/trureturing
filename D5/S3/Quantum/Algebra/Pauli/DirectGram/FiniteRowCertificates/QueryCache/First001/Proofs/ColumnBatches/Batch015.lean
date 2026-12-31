/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch015.coefficient_0083_0748
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0083_0748 :
    rowColumnCheck integerGrams directData pair0083 748 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair0748
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair0748
      1 17 12 22 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0083.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair0748
        83 748 2 1 1 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 12 22 17
        72 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0079 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 22 12 17
        74 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0089 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 22 1
        74 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1475
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 12 1
        72 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0805
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0083_1295 :
    rowColumnCheck integerGrams directData pair0083 1295 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1295
      1 17 23 30 0
      0 0 0 0
      pair_query0083.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1295
        83 1295 2 1 1 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 30 17
        42 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0090 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 30 23 17
        40 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0097 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 30 1
        40 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query2011
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 23 1
        42 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1339 :
    rowColumnCheck integerGrams directData pair0083 1339 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1339
      1 17 24 31 0
      0 0 0 0
      pair_query0083.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1339
        83 1339 2 1 1 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 31 17
        34 1 1 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 24 17
        32 1 1 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 31 1
        32 1 31 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 24 1
        34 1 21 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1382 :
    rowColumnCheck integerGrams directData pair0083 1382 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1382
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1382
      1 17 25 32 0
      0 0 0 0
      pair_query0083.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1382
        83 1382 2 1 1 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 25 32 17
        162 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0092 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 32 25 17
        160 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0099 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 32 1
        160 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1164 ordered_query2145
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 25 1
        162 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query1676
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1424 :
    rowColumnCheck integerGrams directData pair0083 1424 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1424
      1 17 26 33 0
      0 0 0 0
      pair_query0083.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1424
        83 1424 2 1 1 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 26 33 17
        170 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0093 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 33 26 17
        168 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0100 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 33 1
        168 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query2212
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 26 1
        170 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1172 ordered_query1743
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1465 :
    rowColumnCheck integerGrams directData pair0083 1465 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1465
      1 17 27 34 0
      0 0 0 0
      pair_query0083.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1465
        83 1465 2 1 1 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 34 17
        46 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 34 27 17
        44 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0101 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 34 1
        44 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1166 ordered_query2279
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 27 1
        46 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1505 :
    rowColumnCheck integerGrams directData pair0083 1505 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1505
      1 17 28 35 0
      0 0 0 0
      pair_query0083.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1505
        83 1505 2 1 1 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 35 17
        110 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 35 28 17
        108 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0102 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 35 1
        108 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1167 ordered_query2346
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 28 1
        110 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1544 :
    rowColumnCheck integerGrams directData pair0083 1544 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1544
      1 17 29 36 0
      0 0 0 0
      pair_query0083.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1544
        83 1544 2 1 1 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 36 17
        106 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 36 29 17
        104 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0103 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 36 1
        104 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query2413
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 29 1
        106 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1175 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_1820 :
    rowColumnCheck integerGrams directData pair0083 1820 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair1820
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair1820
      1 17 37 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0083.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair1820
        83 1820 2 1 1 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 37 44 17
        9 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0104 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 44 37 17
        11 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0111 ordered_query2496
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 37 44 1
        11 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1176 ordered_query2949
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 37 1
        9 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1183 ordered_query2480
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0083_2026 :
    rowColumnCheck integerGrams directData pair0083 2026 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair2026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair2026
      1 17 45 46 0
      0 0 0 0
      pair_query0083.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair2026
        83 2026 2 1 1 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 45 46 17
        43 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0112 ordered_query3099
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 46 45 17
        41 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0113 ordered_query3032
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 45 46 1
        41 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1184 ordered_query3083
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 46 45 1
        43 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1185 ordered_query3016
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_2075 :
    rowColumnCheck integerGrams directData pair0083 2075 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair2075
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair2075
      1 17 47 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0083.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair2075
        83 2075 2 1 1 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 47 54 17
        25 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0114 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 54 47 17
        27 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0121 ordered_query3166
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 47 54 1
        27 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1186 ordered_query3619
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 47 1
        25 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1193 ordered_query3150
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0083_2201 :
    rowColumnCheck integerGrams directData pair0083 2201 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair2201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair2201
      1 17 55 56 0
      0 0 0 0
      pair_query0083.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair2201
        83 2201 2 1 1 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 55 56 17
        59 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0122 ordered_query3769
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 56 55 17
        57 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0123 ordered_query3702
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 55 56 1
        57 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1194 ordered_query3753
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 56 55 1
        59 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1195 ordered_query3686
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0083_2230 :
    rowColumnCheck integerGrams directData pair0083 2230 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair2230
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair2230
      1 17 57 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0083.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair2230
        83 2230 2 1 1 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 57 64 17
        24 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0124 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 64 57 17
        26 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0131 ordered_query3836
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 57 64 1
        26 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1196 ordered_query4289
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 57 1
        24 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1203 ordered_query3820
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0083_2276 :
    rowColumnCheck integerGrams directData pair0083 2276 = true := by
  apply row_decoded_column integerGrams directData pair0083 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0083 pair2276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0083 pair2276
      1 17 65 66 0
      0 0 0 0
      pair_query0083.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0083 pair2276
        83 2276 2 1 1 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0083 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 65 66 17
        58 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0132 ordered_query4439
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 66 65 17
        56 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0133 ordered_query4372
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 65 66 1
        56 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1204 ordered_query4423
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 66 65 1
        58 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1205 ordered_query4356
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0084_0019 :
    rowColumnCheck integerGrams directData pair0084 19 = true := by
  apply row_decoded_column integerGrams directData pair0084 pair0019
    19 pair_query0019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0084 pair0019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0084 pair0019
      1 18 0 19 0
      0 0 0 0
      pair_query0084.permutations pair_query0019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0084 pair0019
        84 19 130 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0084 pair_query0019
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 0 19 18
        8 1 10 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0067 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 19 0 18
        138 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0086 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 19 1
        138 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1206 ordered_query1274
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 0 1
        8 1 24 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0001
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0960 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0084_0084 :
    rowColumnCheck integerGrams directData pair0084 84 = true := by
  apply row_decoded_column integerGrams directData pair0084 pair0084
    84 pair_query0084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0084 pair0084
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0084 pair0084
      1 18 1 18 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0084.permutations pair_query0084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0084 pair0084
        84 84 130 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0084 pair_query0084
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 18 18
        0 0 1 18 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 18 1 18
        130 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0085 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 18 1
        130 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query1207
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 1 1
        0 0 18 1 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1207 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0084_0148 :
    rowColumnCheck integerGrams directData pair0084 148 = true := by
  apply row_decoded_column integerGrams directData pair0084 pair0148
    148 pair_query0148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0084 pair0148
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0084 pair0148
      1 18 2 17 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0084.permutations pair_query0148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0084 pair0148
        84 148 130 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0084 pair_query0148
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 2 17 18
        128 1 30 34 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0069 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 2 18
        2 1 1 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 17 1
        2 1 12 11 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 2 1
        128 1 24 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0135
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0980 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0084_0211 :
    rowColumnCheck integerGrams directData pair0084 211 = true := by
  apply row_decoded_column integerGrams directData pair0084 pair0211
    211 pair_query0211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0084 pair0211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0084 pair0211
      1 18 3 16 0
      0 0 0 0
      pair_query0084.permutations pair_query0211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0084 pair0211
        84 211 130 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0084 pair_query0211
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 3 16 18
        136 1 20 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0070 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 3 18
        10 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0083 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 16 1
        10 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 3 1
        136 1 14 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0202
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0084_0461 :
    rowColumnCheck integerGrams directData pair0084 461 = true := by
  apply row_decoded_column integerGrams directData pair0084 pair0461
    461 pair_query0461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0084 pair0461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0084 pair0461
      1 18 7 20 0
      0 0 0 0
      pair_query0084.permutations pair_query0461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0084 pair0461
        84 461 130 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0084 pair_query0461
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 7 20 18
        140 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0074 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 20 7 18
        14 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0087 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 20 1
        14 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1213 ordered_query1341
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 7 1
        140 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0470
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
