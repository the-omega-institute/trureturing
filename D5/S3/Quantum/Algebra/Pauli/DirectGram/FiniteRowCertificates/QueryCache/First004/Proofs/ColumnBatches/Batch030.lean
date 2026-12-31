/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch030
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch030.coefficient_0301_1220
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0301_1220 :
    rowColumnCheck integerGrams directData pair0301 1220 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1220
      4 43 21 44 0
      0 0 0 0
      pair_query0301.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1220
        301 1220 69 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 44 43
        66 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 21 43
        7 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 44 4
        7 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2902 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 21 4
        66 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_1515 :
    rowColumnCheck integerGrams directData pair0301 1515 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1515
      4 43 28 45 0
      0 0 0 0
      pair_query0301.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1515
        301 1515 69 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 45 43
        98 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 28 43
        39 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 45 4
        39 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2909 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 28 4
        98 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_1761 :
    rowColumnCheck integerGrams directData pair0301 1761 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1761
      4 43 35 46 0
      0 0 0 0
      pair_query0301.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1761
        301 1761 69 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 46 43
        96 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 35 43
        37 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 46 4
        37 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2916 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 35 4
        96 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_2083 :
    rowColumnCheck integerGrams directData pair0301 2083 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2083
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2083
      4 43 47 62 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0301.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2083
        301 2083 69 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 62 43
        21 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0315 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 47 43
        80 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 62 4
        80 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2928 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 47 4
        21 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0301_2154 :
    rowColumnCheck integerGrams directData pair0301 2154 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2154
      4 43 51 63 0
      0 0 0 0
      pair_query0301.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2154
        301 2154 69 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 63 43
        17 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 51 43
        84 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 63 4
        84 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2932 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 51 4
        17 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_2163 :
    rowColumnCheck integerGrams directData pair0301 2163 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2163
    2163 pair_query2163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2163
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2163
      4 43 52 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0301.permutations pair_query2163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2163
        301 2163 69 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2163
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 57 43
        81 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 52 43
        20 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 57 4
        20 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 52 4
        81 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0301_2181 :
    rowColumnCheck integerGrams directData pair0301 2181 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2181
    2181 pair_query2181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2181
      4 43 53 61 0
      0 0 0 0
      pair_query0301.permutations pair_query2181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2181
        301 2181 69 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2181
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 61 43
        85 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 53 43
        16 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 61 4
        16 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 53 4
        85 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_0302 :
    rowColumnCheck integerGrams directData pair0302 302 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair0302
    302 pair_query0302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0302
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair0302
      4 44 4 44 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0302.permutations pair_query0302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair0302
        302 302 7 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query0302
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 44 44
        0 0 4 44 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 4 44
        7 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 44 4
        7 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 4 4
        0 0 44 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2952 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0302_0977 :
    rowColumnCheck integerGrams directData pair0302 977 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair0977
    977 pair_query0977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0977
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair0977
      4 44 16 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0302.permutations pair_query0977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair0977
        302 977 7 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query0977
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 41 44
        6 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 16 44
        1 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 41 4
        1 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 16 4
        6 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0302_1167 :
    rowColumnCheck integerGrams directData pair0302 1167 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1167
    1167 pair_query1167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1167
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1167
      4 44 20 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0302.permutations pair_query1167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1167
        302 1167 7 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1167
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 37 44
        2 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 20 44
        5 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 37 4
        5 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 20 4
        2 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0302_1219 :
    rowColumnCheck integerGrams directData pair0302 1219 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1219
    1219 pair_query1219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1219
      4 44 21 43 0
      0 0 0 0
      pair_query0302.permutations pair_query1219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1219
        302 1219 7 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1219
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 43 44
        66 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 21 44
        69 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 43 4
        69 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2969 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 21 4
        66 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_1263 :
    rowColumnCheck integerGrams directData pair0302 1263 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1263
    1263 pair_query1263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1263
      4 44 22 42 0
      0 0 0 0
      pair_query0302.permutations pair_query1263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1263
        302 1263 7 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1263
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 42 44
        70 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 22 44
        65 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 42 4
        65 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2970 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 22 4
        70 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2990 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_1477 :
    rowColumnCheck integerGrams directData pair0302 1477 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1477
    1477 pair_query1477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1477
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1477
      4 44 27 46 0
      0 0 0 0
      pair_query0302.permutations pair_query1477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1477
        302 1477 7 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1477
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 46 44
        34 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 27 44
        37 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 46 4
        37 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 27 4
        34 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_1728 :
    rowColumnCheck integerGrams directData pair0302 1728 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1728
    1728 pair_query1728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1728
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1728
      4 44 34 45 0
      0 0 0 0
      pair_query0302.permutations pair_query1728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1728
        302 1728 7 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1728
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 45 44
        32 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 34 44
        39 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 45 4
        39 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2982 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 34 4
        32 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_2155 :
    rowColumnCheck integerGrams directData pair0302 2155 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair2155
    2155 pair_query2155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair2155
      4 44 51 64 0
      0 0 0 0
      pair_query0302.permutations pair_query2155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair2155
        302 2155 7 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2155
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 64 44
        17 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 51 44
        22 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 64 4
        22 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2999 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 51 4
        17 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_2194 :
    rowColumnCheck integerGrams directData pair0302 2194 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair2194
    2194 pair_query2194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair2194
      4 44 54 61 0
      0 0 0 0
      pair_query0302.permutations pair_query2194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair2194
        302 2194 7 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2194
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 61 44
        23 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query4131
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 54 44
        16 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 61 4
        16 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 61 54 4
        23 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3009 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_0303 :
    rowColumnCheck integerGrams directData pair0303 303 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair0303
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair0303
      4 45 4 45 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0303.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair0303
        303 303 39 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 45 45
        0 0 4 45 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 4 45
        39 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 45 4
        39 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 4 4
        0 0 45 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3019 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0303_1176 :
    rowColumnCheck integerGrams directData pair0303 1176 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1176
      4 45 20 46 0
      0 0 0 0
      pair_query0303.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1176
        303 1176 39 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 46 45
        2 1 4 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 20 45
        37 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 46 4
        37 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 20 4
        2 1 27 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_1306 :
    rowColumnCheck integerGrams directData pair0303 1306 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1306
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1306
      4 45 23 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0303.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1306
        303 1306 39 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 41 45
        38 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 23 45
        1 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 41 4
        1 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 23 4
        38 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
