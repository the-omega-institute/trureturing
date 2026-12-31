/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch008.coefficient_0958_2143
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0958_2143 :
    rowColumnCheck integerGrams directData pair0958 2143 = true := by
  apply row_decoded_column integerGrams directData pair0958 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0958 pair2143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0958 pair2143
      16 22 51 52 0
      0 0 0 0
      pair_query0958.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0958 pair2143
        958 2143 64 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0958 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 51 52 22
        23 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1123 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 52 51 22
        87 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1124 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 52 16
        87 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3500
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 51 16
        23 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1526 ordered_query3433
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0958_2229 :
    rowColumnCheck integerGrams directData pair0958 2229 = true := by
  apply row_decoded_column integerGrams directData pair0958 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0958 pair2229
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0958 pair2229
      16 22 57 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0958.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0958 pair2229
        958 2229 64 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0958 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 63 22
        18 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 57 22
        82 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1135 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 63 16
        82 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1531 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 57 16
        18 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0958_2258 :
    rowColumnCheck integerGrams directData pair0958 2258 = true := by
  apply row_decoded_column integerGrams directData pair0958 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0958 pair2258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0958 pair2258
      16 22 61 62 0
      0 0 0 0
      pair_query0958.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0958 pair2258
        958 2258 64 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0958 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 62 22
        22 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1133 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 61 22
        86 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1134 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 62 16
        86 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 61 16
        22 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1536 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0030 :
    rowColumnCheck integerGrams directData pair0959 30 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0030
      16 23 0 30 0
      0 0 0 0
      pair_query0959.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0030
        959 30 32 1 10 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 30 23
        2 1 10 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 0 23
        34 1 20 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 30 16
        34 1 10 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 0 16
        2 1 20 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0097 :
    rowColumnCheck integerGrams directData pair0959 97 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0097
      16 23 1 31 0
      0 0 0 0
      pair_query0959.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0097
        959 97 32 1 10 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 31 23
        10 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 1 23
        42 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 31 16
        42 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 1 16
        10 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0163 :
    rowColumnCheck integerGrams directData pair0959 163 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0163
      16 23 2 32 0
      0 0 0 0
      pair_query0959.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0163
        959 163 32 1 10 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 32 23
        138 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 2 23
        170 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 32 16
        170 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 2 16
        138 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0228 :
    rowColumnCheck integerGrams directData pair0959 228 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0228
      16 23 3 33 0
      0 0 0 0
      pair_query0959.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0228
        959 228 32 1 10 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 33 23
        130 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1075 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 3 23
        162 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 33 16
        162 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 3 16
        130 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0292 :
    rowColumnCheck integerGrams directData pair0959 292 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0292
      16 23 4 34 0
      0 0 0 0
      pair_query0959.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0292
        959 292 32 1 10 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 34 23
        6 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 4 23
        38 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 34 16
        38 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 4 16
        6 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0535 :
    rowColumnCheck integerGrams directData pair0959 535 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0535
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0535
      16 23 8 35 0
      0 0 0 0
      pair_query0959.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0535
        959 535 32 1 10 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 35 23
        70 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 8 23
        102 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 35 16
        102 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 8 16
        70 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0762 :
    rowColumnCheck integerGrams directData pair0959 762 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0762
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0762
      16 23 12 36 0
      0 0 0 0
      pair_query0959.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0762
        959 762 32 1 10 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 36 23
        66 2 10 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 12 23
        98 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 36 16
        98 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 12 16
        66 2 20 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_0959 :
    rowColumnCheck integerGrams directData pair0959 959 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair0959
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair0959
      16 23 16 23 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query0959.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair0959
        959 959 32 1 10 10 20
        (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 23 23
        0 0 16 23 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 16 23
        32 1 30 30 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 23 16
        32 1 20 20 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 16 16
        0 0 23 16 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1557 (by decide +kernel))
  · exact scalar047_04

theorem coefficient_0959_1010 :
    rowColumnCheck integerGrams directData pair0959 1010 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1010
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1010
      16 23 17 24 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1010
        959 1010 32 1 10 11 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 24 23
        8 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1089 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 17 23
        40 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1096 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 24 16
        40 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1558 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 17 16
        8 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1565 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1060 :
    rowColumnCheck integerGrams directData pair0959 1060 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1060
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1060
      16 23 18 25 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1060
        959 1060 32 1 10 12 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 25 23
        136 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1090 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 18 23
        168 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1097 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 25 16
        168 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1559 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 18 16
        136 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1566 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1109 :
    rowColumnCheck integerGrams directData pair0959 1109 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1109
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1109
      16 23 19 26 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1109
        959 1109 32 1 10 13 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 26 23
        128 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1091 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 19 23
        160 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1098 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 26 16
        160 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1560 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 19 16
        128 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1567 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1157 :
    rowColumnCheck integerGrams directData pair0959 1157 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1157
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1157
      16 23 20 27 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1157
        959 1157 32 1 10 14 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 27 23
        4 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1092 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 20 23
        36 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1099 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 27 16
        36 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1561 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 20 16
        4 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1568 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1204 :
    rowColumnCheck integerGrams directData pair0959 1204 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1204
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1204
      16 23 21 28 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1204
        959 1204 32 1 10 15 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 28 23
        68 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1093 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 21 23
        100 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1100 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 28 16
        100 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1562 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 21 16
        68 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1569 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1250 :
    rowColumnCheck integerGrams directData pair0959 1250 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1250
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1250
      16 23 22 29 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1250
        959 1250 32 1 10 16 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 29 23
        64 1 4 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1094 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 22 23
        96 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1101 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 29 16
        96 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1563 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 22 16
        64 1 5 14 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1570 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0214 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0959_1822 :
    rowColumnCheck integerGrams directData pair0959 1822 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair1822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair1822
      16 23 37 46 0
      0 0 0 0
      pair_query0959.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair1822
        959 1822 32 1 10 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 46 23
        3 2 1 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 37 23
        35 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 46 16
        35 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 37 16
        3 2 8 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0959_2003 :
    rowColumnCheck integerGrams directData pair0959 2003 = true := by
  apply row_decoded_column integerGrams directData pair0959 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0959 pair2003
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0959 pair2003
      16 23 44 45 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0959.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0959 pair2003
        959 2003 32 1 10 17 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0959 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 45 23
        1 1 7 18 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1116 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 44 23
        33 2 9 19 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 45 16
        33 2 8 18 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1585 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 44 16
        1 1 8 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0337 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
