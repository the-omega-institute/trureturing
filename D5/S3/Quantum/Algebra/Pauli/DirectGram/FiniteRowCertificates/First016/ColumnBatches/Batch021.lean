/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch021
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch021.coefficient_0976_1437
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0976_1437 :
    rowColumnCheck integerGrams directData pair0976 1437 = true := by
  apply row_decoded_column integerGrams directData pair0976 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1437
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0976 pair1437
      16 40 26 46 0
      0 0 0 0
      pair_query0976.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0976 pair1437
        976 1437 131 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 46 40
        160 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 26 40
        35 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 46 16
        35 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2706 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 26 16
        160 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2726 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0976_1695 :
    rowColumnCheck integerGrams directData pair0976 1695 = true := by
  apply row_decoded_column integerGrams directData pair0976 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0976 pair1695
      16 40 33 45 0
      0 0 0 0
      pair_query0976.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0976 pair1695
        976 1695 131 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 45 40
        162 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 33 40
        33 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 45 16
        33 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 33 16
        162 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2725 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0976_2139 :
    rowColumnCheck integerGrams directData pair0976 2139 = true := by
  apply row_decoded_column integerGrams directData pair0976 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair2139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0976 pair2139
      16 40 50 64 0
      0 0 0 0
      pair_query0976.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0976 pair2139
        976 2139 131 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0976 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 50 64 40
        147 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1122 ordered_query4328
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 50 40
        16 1 7 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 64 16
        16 1 33 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 64 50 16
        147 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2744 ordered_query3366
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0976_2193 :
    rowColumnCheck integerGrams directData pair0976 2193 = true := by
  apply row_decoded_column integerGrams directData pair0976 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair2193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0976 pair2193
      16 40 54 60 0
      0 0 0 0
      pair_query0976.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0976 pair2193
        976 2193 131 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0976 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 60 40
        17 1 7 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 54 40
        146 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1132 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 60 16
        146 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 54 16
        17 1 23 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0937 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_0302 :
    rowColumnCheck integerGrams directData pair0977 302 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair0302
    302 pair_query0302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair0302
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair0302
      16 41 4 44 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0977.permutations pair_query0302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair0302
        977 302 7 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query0302
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 44 41
        6 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 4 41
        1 1 7 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 44 16
        1 1 14 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2751 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 4 16
        6 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0977_0977 :
    rowColumnCheck integerGrams directData pair0977 977 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair0977
    977 pair_query0977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair0977
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair0977
      16 41 16 41 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0977.permutations pair_query0977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair0977
        977 977 7 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query0977
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 41 41
        0 0 16 41 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 16 41
        7 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 41 16
        7 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 16 16
        0 0 41 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2763 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0977_1167 :
    rowColumnCheck integerGrams directData pair0977 1167 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair1167
    1167 pair_query1167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1167
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair1167
      16 41 20 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0977.permutations pair_query1167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair1167
        977 1167 7 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1167
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 37 41
        4 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 20 41
        3 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 37 16
        3 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 20 16
        4 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2784 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0977_1219 :
    rowColumnCheck integerGrams directData pair0977 1219 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair1219
    1219 pair_query1219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair1219
      16 41 21 43 0
      0 0 0 0
      pair_query0977.permutations pair_query1219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair1219
        977 1219 7 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1219
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 43 41
        68 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 21 41
        67 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 43 16
        67 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2768 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 21 16
        68 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_1263 :
    rowColumnCheck integerGrams directData pair0977 1263 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair1263
    1263 pair_query1263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair1263
      16 41 22 42 0
      0 0 0 0
      pair_query0977.permutations pair_query1263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair1263
        977 1263 7 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1263
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 42 41
        64 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 22 41
        71 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1114 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 42 16
        71 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 22 16
        64 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_1477 :
    rowColumnCheck integerGrams directData pair0977 1477 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair1477
    1477 pair_query1477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1477
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair1477
      16 41 27 46 0
      0 0 0 0
      pair_query0977.permutations pair_query1477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair1477
        977 1477 7 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1477
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 46 41
        36 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 27 41
        35 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 46 16
        35 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2774 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 27 16
        36 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2793 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_1728 :
    rowColumnCheck integerGrams directData pair0977 1728 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair1728
    1728 pair_query1728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1728
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair1728
      16 41 34 45 0
      0 0 0 0
      pair_query0977.permutations pair_query1728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair1728
        977 1728 7 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1728
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 45 41
        38 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 34 41
        33 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 45 16
        33 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2781 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 34 16
        38 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_2155 :
    rowColumnCheck integerGrams directData pair0977 2155 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair2155
    2155 pair_query2155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair2155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair2155
      16 41 51 64 0
      0 0 0 0
      pair_query0977.permutations pair_query2155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair2155
        977 2155 7 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query2155
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 51 64 41
        23 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1123 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 51 41
        16 1 7 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 64 16
        16 1 34 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 51 16
        23 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2811 ordered_query3433
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0977_2194 :
    rowColumnCheck integerGrams directData pair0977 2194 = true := by
  apply row_decoded_column integerGrams directData pair0977 pair2194
    2194 pair_query2194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair2194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0977 pair2194
      16 41 54 61 0
      0 0 0 0
      pair_query0977.permutations pair_query2194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0977 pair2194
        977 2194 7 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0977 pair_query2194
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 61 41
        17 1 7 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 54 41
        22 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1133 ordered_query3659
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 54 61 16
        22 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2801 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 54 16
        17 1 24 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2808 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0977 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0978_0544 :
    rowColumnCheck integerGrams directData pair0978 544 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair0544
    544 pair_query0544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair0544
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair0544
      16 42 8 44 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0978.permutations pair_query0544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair0544
        978 544 71 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query0544
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 44 42
        70 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query2990
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 8 42
        1 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 44 16
        1 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 44 8 16
        70 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2858 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0978_0978 :
    rowColumnCheck integerGrams directData pair0978 978 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair0978
    978 pair_query0978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair0978
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair0978
      16 42 16 42 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0978.permutations pair_query0978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair0978
        978 978 71 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query0978
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 42 42
        0 0 16 42 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 16 42
        71 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1114 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 42 16
        71 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2830 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 16 16
        0 0 42 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2856 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2830 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0978_1173 :
    rowColumnCheck integerGrams directData pair0978 1173 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair1173
    1173 pair_query1173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair1173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair1173
      16 42 20 43 0
      0 0 0 0
      pair_query0978.permutations pair_query1173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair1173
        978 1173 71 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query1173
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 43 42
        4 1 4 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 20 42
        67 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query1382
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 20 43 16
        67 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2834 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 20 16
        4 1 27 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0978_1213 :
    rowColumnCheck integerGrams directData pair0978 1213 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair1213
    1213 pair_query1213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair1213
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair1213
      16 42 21 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0978.permutations pair_query1213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair1213
        978 1213 71 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query1213
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 37 42
        68 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 21 42
        3 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 37 16
        3 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2835 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 21 16
        68 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2851 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0978_1262 :
    rowColumnCheck integerGrams directData pair0978 1262 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair1262
    1262 pair_query1262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair1262
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair1262
      16 42 22 41 0
      0 0 0 0
      pair_query0978.permutations pair_query1262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair1262
        978 1262 71 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query1262
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 41 42
        64 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 22 42
        7 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 41 16
        7 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 22 16
        64 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0978_1516 :
    rowColumnCheck integerGrams directData pair0978 1516 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair1516
    1516 pair_query1516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair1516
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair1516
      16 42 28 46 0
      0 0 0 0
      pair_query0978.permutations pair_query1516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair1516
        978 1516 71 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query1516
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 46 42
        100 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query3124
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 28 42
        35 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 46 16
        35 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2842 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 46 28 16
        100 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2860 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0978_1760 :
    rowColumnCheck integerGrams directData pair0978 1760 = true := by
  apply row_decoded_column integerGrams directData pair0978 pair1760
    1760 pair_query1760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair1760
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0978 pair1760
      16 42 35 45 0
      0 0 0 0
      pair_query0978.permutations pair_query1760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0978 pair1760
        978 1760 71 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0978 pair_query1760
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 45 42
        102 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query3057
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 35 42
        33 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 45 16
        33 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2849 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 45 35 16
        102 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2859 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
