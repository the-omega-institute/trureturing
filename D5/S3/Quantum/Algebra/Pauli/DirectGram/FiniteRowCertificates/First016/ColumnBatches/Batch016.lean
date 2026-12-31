/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch016.coefficient_0968_2113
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0968_2113 :
    rowColumnCheck integerGrams directData pair0968 2113 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair2113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair2113
      16 32 49 55 0
      0 0 0 0
      pair_query0968.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair2113
        968 2113 170 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 49 55 32
        155 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1121 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 49 32
        49 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query3315
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 49 55 16
        49 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2193 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 49 16
        155 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3299
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0968_2248 :
    rowColumnCheck integerGrams directData pair0968 2248 = true := by
  apply row_decoded_column integerGrams directData pair0968 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0968 pair2248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0968 pair2248
      16 32 59 65 0
      0 0 0 0
      pair_query0968.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0968 pair2248
        968 2248 170 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0968 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 59 65 32
        154 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1131 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 59 32
        48 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query3985
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 59 65 16
        48 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2203 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 59 16
        154 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query3969
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0026 :
    rowColumnCheck integerGrams directData pair0969 26 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0026
    26 pair_query0026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0026
      16 33 0 26 0
      0 0 0 0
      pair_query0969.permutations pair_query0026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0026
        969 26 162 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0026
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 26 33
        2 1 10 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 0 33
        160 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 26 16
        160 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 0 16
        2 1 33 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0091 :
    rowColumnCheck integerGrams directData pair0969 91 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0091
    91 pair_query0091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0091
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0091
      16 33 1 25 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0969.permutations pair_query0091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0091
        969 91 162 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0091
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 25 33
        10 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 1 33
        168 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1097 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 25 16
        168 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2212 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 1 16
        10 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2236 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0969_0155 :
    rowColumnCheck integerGrams directData pair0969 155 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0155
    155 pair_query0155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0155
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0155
      16 33 2 24 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0969.permutations pair_query0155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0155
        969 155 162 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0155
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 24 33
        138 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 2 33
        40 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 24 16
        40 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 2 16
        138 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0969_0218 :
    rowColumnCheck integerGrams directData pair0969 218 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0218
    218 pair_query0218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0218
      16 33 3 23 0
      0 0 0 0
      pair_query0969.permutations pair_query0218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0218
        969 218 162 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0218
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 23 33
        130 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1075 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 3 33
        32 1 30 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 23 16
        32 1 13 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 3 16
        130 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0468 :
    rowColumnCheck integerGrams directData pair0969 468 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0468
    468 pair_query0468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0468
      16 33 7 27 0
      0 0 0 0
      pair_query0969.permutations pair_query0468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0468
        969 468 162 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0468
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 27 33
        134 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1079 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 7 33
        36 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 27 16
        36 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2218 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 7 16
        134 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0699 :
    rowColumnCheck integerGrams directData pair0969 699 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0699
    699 pair_query0699.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0699
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0699
      16 33 11 28 0
      0 0 0 0
      pair_query0969.permutations pair_query0699.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0699
        969 699 162 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0699
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 28 33
        198 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 11 33
        100 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 28 16
        100 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2222 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 11 16
        198 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0914 :
    rowColumnCheck integerGrams directData pair0969 914 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0914
    914 pair_query0914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0914
      16 33 15 29 0
      0 0 0 0
      pair_query0969.permutations pair_query0914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0914
        969 914 162 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0914
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 29 33
        194 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1087 ordered_query1976
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 15 33
        96 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 29 16
        96 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 29 15 16
        194 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2240 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_0969 :
    rowColumnCheck integerGrams directData pair0969 969 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair0969
    969 pair_query0969.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair0969
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair0969
      16 33 16 33 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0969.permutations pair_query0969.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair0969
        969 969 162 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query0969
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 33 33
        0 0 16 33 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 16 33
        162 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 33 16
        162 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 16 16
        0 0 33 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2227 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0969_1018 :
    rowColumnCheck integerGrams directData pair0969 1018 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair1018
    1018 pair_query1018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair1018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair1018
      16 33 17 32 0
      0 0 0 0
      pair_query0969.permutations pair_query1018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair1018
        969 1018 162 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query1018
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 32 33
        8 1 4 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 17 33
        170 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 32 16
        170 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2228 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 17 16
        8 1 36 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_1066 :
    rowColumnCheck integerGrams directData pair0969 1066 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair1066
    1066 pair_query1066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair1066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair1066
      16 33 18 31 0
      0 0 0 0
      pair_query0969.permutations pair_query1066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair1066
        969 1066 162 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query1066
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 31 33
        136 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 18 33
        42 2 20 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 31 16
        42 2 27 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2229 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 18 16
        136 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_1113 :
    rowColumnCheck integerGrams directData pair0969 1113 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair1113
    1113 pair_query1113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair1113
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair1113
      16 33 19 30 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0969.permutations pair_query1113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair1113
        969 1113 162 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query1113
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 30 33
        128 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 19 33
        34 1 20 23 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 30 16
        34 1 33 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2230 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 19 16
        128 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0969_1905 :
    rowColumnCheck integerGrams directData pair0969 1905 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair1905
    1905 pair_query1905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair1905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair1905
      16 33 40 45 0
      0 0 0 0
      pair_query0969.permutations pair_query1905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair1905
        969 1905 162 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query1905
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 45 33
        131 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1112 ordered_query3048
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 45 40 33
        33 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1117 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 45 16
        33 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2251 ordered_query3031
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 45 40 16
        131 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2256 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_2130 :
    rowColumnCheck integerGrams directData pair0969 2130 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair2130
    2130 pair_query2130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair2130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair2130
      16 33 50 55 0
      0 0 0 0
      pair_query0969.permutations pair_query2130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair2130
        969 2130 162 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query2130
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 50 55 33
        147 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1122 ordered_query3718
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 55 50 33
        49 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1127 ordered_query3383
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 50 55 16
        49 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2261 ordered_query3701
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 55 50 16
        147 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2266 ordered_query3366
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0969_2255 :
    rowColumnCheck integerGrams directData pair0969 2255 = true := by
  apply row_decoded_column integerGrams directData pair0969 pair2255
    2255 pair_query2255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0969 pair2255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0969 pair2255
      16 33 60 65 0
      0 0 0 0
      pair_query0969.permutations pair_query2255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0969 pair2255
        969 2255 162 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0969 pair_query2255
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 65 33
        146 3 1 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1132 ordered_query4388
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 65 60 33
        48 2 9 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1137 ordered_query4053
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 60 65 16
        48 2 4 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2271 ordered_query4371
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 65 60 16
        146 3 6 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2276 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0970_0027 :
    rowColumnCheck integerGrams directData pair0970 27 = true := by
  apply row_decoded_column integerGrams directData pair0970 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0970 pair0027
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0970 pair0027
      16 34 0 27 0
      0 0 0 0
      pair_query0970.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0970 pair0027
        970 27 38 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0970 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 27 34
        2 1 10 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 0 34
        36 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 27 16
        36 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2278 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 0 16
        2 1 34 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0970_0281 :
    rowColumnCheck integerGrams directData pair0970 281 = true := by
  apply row_decoded_column integerGrams directData pair0970 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0970 pair0281
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0970 pair0281
      16 34 4 23 0
      0 0 0 0
      pair_query0970.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0970 pair0281
        970 281 38 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0970 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 23 34
        6 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 4 34
        32 1 30 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 23 16
        32 1 14 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 4 16
        6 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0970_0344 :
    rowColumnCheck integerGrams directData pair0970 344 = true := by
  apply row_decoded_column integerGrams directData pair0970 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0970 pair0344
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0970 pair0344
      16 34 5 24 0
      0 0 0 0
      pair_query0970.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0970 pair0344
        970 344 38 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0970 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 24 34
        14 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 5 34
        40 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query0369
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 5 24 16
        40 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2283 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 5 16
        14 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2302 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
