/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch024
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch024.coefficient_0981_1724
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0981_1724 :
    rowColumnCheck integerGrams directData pair0981 1724 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair1724
    1724 pair_query1724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair1724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair1724
      16 45 34 41 0
      0 0 0 0
      pair_query0981.permutations pair_query1724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair1724
        981 1724 33 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query1724
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 41 45
        38 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 34 45
        7 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 41 16
        7 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 34 16
        38 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0981_1757 :
    rowColumnCheck integerGrams directData pair0981 1757 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair1757
    1757 pair_query1757.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair1757
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair1757
      16 45 35 42 0
      0 0 0 0
      pair_query0981.permutations pair_query1757.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair1757
        981 1757 33 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query1757
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 42 45
        102 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 35 45
        71 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1114 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 42 16
        71 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 35 16
        102 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0981_1789 :
    rowColumnCheck integerGrams directData pair0981 1789 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair1789
    1789 pair_query1789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair1789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair1789
      16 45 36 43 0
      0 0 0 0
      pair_query0981.permutations pair_query1789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair1789
        981 1789 33 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query1789
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 43 45
        98 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 36 45
        67 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 43 16
        67 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 36 16
        98 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0981_2087 :
    rowColumnCheck integerGrams directData pair0981 2087 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair2087
    2087 pair_query2087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair2087
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair2087
      16 45 47 66 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0981.permutations pair_query2087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair2087
        981 2087 33 2 9 10 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query2087
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 66 45
        19 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1119 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 47 45
        50 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 66 16
        50 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 47 16
        19 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0981_2198 :
    rowColumnCheck integerGrams directData pair0981 2198 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair2198
    2198 pair_query2198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair2198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair2198
      16 45 54 65 0
      0 0 0 0
      pair_query0981.permutations pair_query2198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair2198
        981 2198 33 2 9 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query2198
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 65 45
        17 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 54 45
        48 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 65 16
        48 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 54 16
        17 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0981_2209 :
    rowColumnCheck integerGrams directData pair0981 2209 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair2209
    2209 pair_query2209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair2209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair2209
      16 45 55 64 0
      0 0 0 0
      pair_query0981.permutations pair_query2209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair2209
        981 2209 33 2 9 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query2209
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 64 45
        49 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 55 45
        16 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 64 16
        16 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 55 16
        49 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0981_2213 :
    rowColumnCheck integerGrams directData pair0981 2213 = true := by
  apply row_decoded_column integerGrams directData pair0981 pair2213
    2213 pair_query2213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0981 pair2213
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0981 pair2213
      16 45 56 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0981.permutations pair_query2213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0981 pair2213
        981 2213 33 2 9 11 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0981 pair_query2213
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 57 45
        51 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1128 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 57 56 45
        18 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1129 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 57 16
        18 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query3835
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 56 16
        51 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0982_0045 :
    rowColumnCheck integerGrams directData pair0982 45 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair0045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair0045
      16 46 0 45 0
      0 0 0 0
      pair_query0982.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair0045
        982 45 35 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 45 46
        2 1 10 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 0 46
        33 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 45 16
        33 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 0 16
        2 1 37 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_0982 :
    rowColumnCheck integerGrams directData pair0982 982 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair0982
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair0982
      16 46 16 46 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0982.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair0982
        982 982 35 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 46 46
        0 0 16 46 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 16 46
        35 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 46 16
        35 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 16 16
        0 0 46 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3098 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0982_1302 :
    rowColumnCheck integerGrams directData pair0982 1302 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1302
      16 46 23 37 0
      0 0 0 0
      pair_query0982.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1302
        982 1302 35 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 37 46
        32 1 30 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 37 23 46
        3 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1109 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 37 16
        3 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2495
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 23 16
        32 1 17 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1346 :
    rowColumnCheck integerGrams directData pair0982 1346 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1346
      16 46 24 38 0
      0 0 0 0
      pair_query0982.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1346
        982 1346 35 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 38 46
        40 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 38 24 46
        11 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1110 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 38 16
        11 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3106 ordered_query2562
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 24 16
        40 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3120 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1389 :
    rowColumnCheck integerGrams directData pair0982 1389 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1389
      16 46 25 39 0
      0 0 0 0
      pair_query0982.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1389
        982 1389 35 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 39 46
        168 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 39 25 46
        139 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1111 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 39 16
        139 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query2629
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 25 16
        168 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3121 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1431 :
    rowColumnCheck integerGrams directData pair0982 1431 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1431
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1431
      16 46 26 40 0
      0 0 0 0
      pair_query0982.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1431
        982 1431 35 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 40 46
        160 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 26 46
        131 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1112 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 40 16
        131 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3108 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 26 16
        160 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1472 :
    rowColumnCheck integerGrams directData pair0982 1472 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1472
      16 46 27 41 0
      0 0 0 0
      pair_query0982.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1472
        982 1472 35 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 41 46
        36 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 41 27 46
        7 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1113 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 41 16
        7 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2763
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 27 16
        36 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1512 :
    rowColumnCheck integerGrams directData pair0982 1512 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1512
      16 46 28 42 0
      0 0 0 0
      pair_query0982.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1512
        982 1512 35 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 42 46
        100 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 28 46
        71 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1114 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 42 16
        71 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 28 16
        100 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1551 :
    rowColumnCheck integerGrams directData pair0982 1551 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1551
    1551 pair_query1551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1551
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1551
      16 46 29 43 0
      0 0 0 0
      pair_query0982.permutations pair_query1551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1551
        982 1551 35 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1551
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 43 46
        96 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 29 46
        67 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 43 16
        67 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 29 16
        96 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0982_1589 :
    rowColumnCheck integerGrams directData pair0982 1589 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair1589
    1589 pair_query1589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair1589
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair1589
      16 46 30 44 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0982.permutations pair_query1589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair1589
        982 1589 35 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query1589
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 44 46
        34 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 30 46
        1 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 44 16
        1 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 30 16
        34 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0982_2086 :
    rowColumnCheck integerGrams directData pair0982 2086 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair2086
    2086 pair_query2086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair2086
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair2086
      16 46 47 65 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0982.permutations pair_query2086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair2086
        982 2086 35 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query2086
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 47 65 46
        19 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1119 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 47 46
        48 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1137 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 65 16
        48 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3129 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 47 16
        19 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3165
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0982_2199 :
    rowColumnCheck integerGrams directData pair0982 2199 = true := by
  apply row_decoded_column integerGrams directData pair0982 pair2199
    2199 pair_query2199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0982 pair2199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0982 pair2199
      16 46 54 66 0
      0 0 0 0
      pair_query0982.permutations pair_query2199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0982 pair2199
        982 2199 35 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0982 pair_query2199
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 66 46
        17 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 54 46
        50 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 66 16
        50 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3136 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 54 16
        17 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
