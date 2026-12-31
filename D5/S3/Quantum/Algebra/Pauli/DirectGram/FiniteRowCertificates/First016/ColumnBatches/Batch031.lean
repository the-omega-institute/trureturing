/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch031
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch031.coefficient_0992_2024
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0992_2024 :
    rowColumnCheck integerGrams directData pair0992 2024 = true := by
  apply row_decoded_column integerGrams directData pair0992 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0992 pair2024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0992 pair2024
      16 56 44 66 0
      0 0 0 0
      pair_query0992.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0992 pair2024
        992 2024 51 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0992 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 66 56
        1 1 7 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 44 56
        50 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 66 16
        50 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 44 16
        1 1 29 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0992_2037 :
    rowColumnCheck integerGrams directData pair0992 2037 = true := by
  apply row_decoded_column integerGrams directData pair0992 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0992 pair2037
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0992 pair2037
      16 56 45 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0992.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0992 pair2037
        992 2037 51 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0992 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 57 56
        33 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1117 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 45 56
        18 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1129 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 57 16
        18 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 45 16
        33 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3809 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0992_2065 :
    rowColumnCheck integerGrams directData pair0992 2065 = true := by
  apply row_decoded_column integerGrams directData pair0992 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0992 pair2065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0992 pair2065
      16 56 46 64 0
      0 0 0 0
      pair_query0992.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0992 pair2065
        992 2065 51 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0992 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 64 56
        35 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 46 56
        16 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 64 16
        16 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 46 16
        35 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3816 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0993_0064 :
    rowColumnCheck integerGrams directData pair0993 64 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair0064
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair0064
      16 57 0 64 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0993.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair0064
        993 64 18 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 64 57
        2 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1072 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 0 57
        16 1 7 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1136 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 64 16
        16 1 10 17 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 0 16
        2 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3883 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0993_0993 :
    rowColumnCheck integerGrams directData pair0993 993 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair0993
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair0993
      16 57 16 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0993.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair0993
        993 993 18 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 57 57
        0 0 16 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 16 57
        18 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1129 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 57 16
        18 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 16 16
        0 0 57 16 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3835 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0993_1044 :
    rowColumnCheck integerGrams directData pair0993 1044 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1044
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1044
      16 57 17 58 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1044
        993 1044 18 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 58 57
        8 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 17 57
        26 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1130 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 58 16
        26 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3836 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 17 16
        8 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1094 :
    rowColumnCheck integerGrams directData pair0993 1094 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1094
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1094
      16 57 18 59 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1094
        993 1094 18 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 59 57
        136 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 59 18 57
        154 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1131 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 59 16
        154 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3837 ordered_query3969
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 18 16
        136 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1143 :
    rowColumnCheck integerGrams directData pair0993 1143 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1143
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1143
      16 57 19 60 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1143
        993 1143 18 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 60 57
        128 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 19 57
        146 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1132 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 60 16
        146 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3838 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 19 16
        128 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1191 :
    rowColumnCheck integerGrams directData pair0993 1191 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1191
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1191
      16 57 20 61 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1191
        993 1191 18 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 61 57
        4 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 61 20 57
        22 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1133 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 61 16
        22 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3839 ordered_query4103
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 20 16
        4 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1238 :
    rowColumnCheck integerGrams directData pair0993 1238 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1238
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1238
      16 57 21 62 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1238
        993 1238 18 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 62 57
        68 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 21 57
        86 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1134 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 62 16
        86 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3840 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 21 16
        68 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1284 :
    rowColumnCheck integerGrams directData pair0993 1284 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1284
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1284
      16 57 22 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0993.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1284
        993 1284 18 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 63 57
        64 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 22 57
        82 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1135 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 63 16
        82 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3841 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 22 16
        64 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0993_1331 :
    rowColumnCheck integerGrams directData pair0993 1331 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1331
      16 57 23 66 0
      0 0 0 0
      pair_query0993.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1331
        993 1331 18 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 66 57
        32 1 30 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 23 57
        50 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 66 16
        50 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 23 16
        32 1 9 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0993_1610 :
    rowColumnCheck integerGrams directData pair0993 1610 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1610
      16 57 30 65 0
      0 0 0 0
      pair_query0993.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1610
        993 1610 18 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 65 57
        34 1 20 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 30 57
        48 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 65 16
        48 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 30 16
        34 1 9 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0993_1830 :
    rowColumnCheck integerGrams directData pair0993 1830 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair1830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair1830
      16 57 37 54 0
      0 0 0 0
      pair_query0993.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair1830
        993 1830 18 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 54 57
        3 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 37 57
        17 1 7 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 54 16
        17 1 30 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 37 16
        3 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0993_2005 :
    rowColumnCheck integerGrams directData pair0993 2005 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair2005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair2005
      16 57 44 47 0
      0 0 0 0
      pair_query0993.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair2005
        993 2005 18 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 47 57
        1 1 7 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 44 57
        19 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1119 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 47 16
        19 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 44 16
        1 1 30 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0993_2036 :
    rowColumnCheck integerGrams directData pair0993 2036 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair2036
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair2036
      16 57 45 56 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0993.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair2036
        993 2036 18 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 56 57
        33 2 9 21 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1117 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 45 57
        51 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1128 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 56 16
        51 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 45 16
        33 2 24 18 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3875 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0993_2056 :
    rowColumnCheck integerGrams directData pair0993 2056 = true := by
  apply row_decoded_column integerGrams directData pair0993 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0993 pair2056
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0993 pair2056
      16 57 46 55 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0993.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0993 pair2056
        993 2056 18 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0993 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 55 57
        35 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 46 57
        49 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 55 16
        49 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 46 16
        35 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0994_0130 :
    rowColumnCheck integerGrams directData pair0994 130 = true := by
  apply row_decoded_column integerGrams directData pair0994 pair0130
    130 pair_query0130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0994 pair0130
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0994 pair0130
      16 58 1 64 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0994.permutations pair_query0130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0994 pair0130
        994 130 26 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0994 pair_query0130
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 64 58
        10 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 1 58
        16 1 7 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 64 16
        16 1 11 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0457 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 1 16
        10 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0994_0994 :
    rowColumnCheck integerGrams directData pair0994 994 = true := by
  apply row_decoded_column integerGrams directData pair0994 pair0994
    994 pair_query0994.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0994 pair0994
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0994 pair0994
      16 58 16 58 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0994.permutations pair_query0994.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0994 pair0994
        994 994 26 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0994 pair_query0994
        holo_map026 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 58 58
        0 0 16 58 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 58 16 58
        26 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1130 ordered_query1130
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 16 58 16
        26 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3902 ordered_query3902
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 16 16
        0 0 58 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3902 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
