/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch013.coefficient_0965_0534
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0965_0534 :
    rowColumnCheck integerGrams directData pair0965 534 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0534
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0534
      16 29 8 34 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0965.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0534
        965 534 96 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 34 29
        70 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1080 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 8 29
        38 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1106 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 34 16
        38 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1951 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 8 16
        70 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1977 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0965_0756 :
    rowColumnCheck integerGrams directData pair0965 756 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0756
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0756
      16 29 12 30 0
      0 0 0 0
      pair_query0965.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0756
        965 756 96 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 30 29
        66 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 12 29
        34 1 20 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 30 16
        34 1 16 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 12 16
        66 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_0811 :
    rowColumnCheck integerGrams directData pair0965 811 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0811
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0811
      16 29 13 31 0
      0 0 0 0
      pair_query0965.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0811
        965 811 96 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 31 29
        74 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 13 29
        42 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 31 16
        42 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1956 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 13 16
        74 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1974 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_0865 :
    rowColumnCheck integerGrams directData pair0965 865 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0865
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0865
      16 29 14 32 0
      0 0 0 0
      pair_query0965.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0865
        965 865 96 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 32 29
        202 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1086 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 14 29
        170 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 32 16
        170 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1957 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 14 16
        202 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1975 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_0918 :
    rowColumnCheck integerGrams directData pair0965 918 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0918
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0918
      16 29 15 33 0
      0 0 0 0
      pair_query0965.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0918
        965 918 96 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 33 29
        194 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1087 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 15 29
        162 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1034
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 15 33 16
        162 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1958 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 15 16
        194 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1976 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_0965 :
    rowColumnCheck integerGrams directData pair0965 965 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair0965
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair0965
      16 29 16 29 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0965.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair0965
        965 965 96 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 29 29
        0 0 16 29 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 16 29
        96 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 29 16
        96 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 16 16
        0 0 29 16 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1959 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0965_1158 :
    rowColumnCheck integerGrams directData pair0965 1158 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair1158
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair1158
      16 29 20 28 0
      0 0 0 0
      pair_query0965.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair1158
        965 1158 96 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 28 29
        4 1 4 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 20 29
        100 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 28 16
        100 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 20 16
        4 1 35 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_1203 :
    rowColumnCheck integerGrams directData pair0965 1203 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair1203
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair1203
      16 29 21 27 0
      0 0 0 0
      pair_query0965.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair1203
        965 1203 96 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 27 29
        68 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 21 29
        36 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 27 16
        36 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 21 16
        68 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_1244 :
    rowColumnCheck integerGrams directData pair0965 1244 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair1244
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair1244
      16 29 22 23 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0965.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair1244
        965 1244 96 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 23 29
        64 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 22 29
        32 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 23 16
        32 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 22 16
        64 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0965_1981 :
    rowColumnCheck integerGrams directData pair0965 1981 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair1981
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair1981
      16 29 43 46 0
      0 0 0 0
      pair_query0965.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair1981
        965 1981 96 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 43 46 29
        67 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1115 ordered_query3111
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 46 43 29
        35 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1118 ordered_query2910
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 43 46 16
        35 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1986 ordered_query3098
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 46 43 16
        67 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1989 ordered_query2897
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_2176 :
    rowColumnCheck integerGrams directData pair0965 2176 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair2176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair2176
      16 29 53 56 0
      0 0 0 0
      pair_query0965.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair2176
        965 2176 96 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 53 56 29
        83 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1125 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 56 53 29
        51 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1128 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 56 16
        51 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1996 ordered_query3768
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 53 16
        83 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1999 ordered_query3567
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0965_2271 :
    rowColumnCheck integerGrams directData pair0965 2271 = true := by
  apply row_decoded_column integerGrams directData pair0965 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0965 pair2271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0965 pair2271
      16 29 63 66 0
      0 0 0 0
      pair_query0965.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0965 pair2271
        965 2271 96 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0965 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 63 66 29
        82 3 1 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1135 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 66 63 29
        50 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1138 ordered_query4250
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 63 66 16
        50 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2006 ordered_query4438
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 63 16
        82 3 5 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2009 ordered_query4237
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0023 :
    rowColumnCheck integerGrams directData pair0966 23 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0023
      16 30 0 23 0
      0 0 0 0
      pair_query0966.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0023
        966 23 34 1 10 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 23 30
        2 1 10 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 0 30
        32 1 30 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 23 16
        32 1 10 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 0 16
        2 1 30 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0090 :
    rowColumnCheck integerGrams directData pair0966 90 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0090
      16 30 1 24 0
      0 0 0 0
      pair_query0966.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0090
        966 90 34 1 10 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 24 30
        10 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 1 30
        40 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 24 16
        40 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 1 16
        10 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0156 :
    rowColumnCheck integerGrams directData pair0966 156 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0156
      16 30 2 25 0
      0 0 0 0
      pair_query0966.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0156
        966 156 34 1 10 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 25 30
        138 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 2 30
        168 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 25 16
        168 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 2 16
        138 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0221 :
    rowColumnCheck integerGrams directData pair0966 221 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0221
      16 30 3 26 0
      0 0 0 0
      pair_query0966.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0221
        966 221 34 1 10 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 26 30
        130 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1075 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 3 30
        160 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 26 16
        160 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 3 16
        130 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0285 :
    rowColumnCheck integerGrams directData pair0966 285 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0285
      16 30 4 27 0
      0 0 0 0
      pair_query0966.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0285
        966 285 34 1 10 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 27 30
        6 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 4 30
        36 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 27 16
        36 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 4 16
        6 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0528 :
    rowColumnCheck integerGrams directData pair0966 528 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0528
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0528
      16 30 8 28 0
      0 0 0 0
      pair_query0966.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0528
        966 528 34 1 10 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 28 30
        70 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 8 30
        100 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 28 16
        100 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 8 16
        70 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0755 :
    rowColumnCheck integerGrams directData pair0966 755 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0755
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0755
      16 30 12 29 0
      0 0 0 0
      pair_query0966.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0755
        966 755 34 1 10 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 29 30
        66 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 12 30
        96 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 29 16
        96 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 12 16
        66 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0966_0966 :
    rowColumnCheck integerGrams directData pair0966 966 = true := by
  apply row_decoded_column integerGrams directData pair0966 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0966 pair0966
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0966 pair0966
      16 30 16 30 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query0966.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0966 pair0966
        966 966 34 1 10 10 20
        (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query0966 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 30 30
        0 0 16 30 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 16 30
        34 1 20 20 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 30 16
        34 1 30 30 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 16 16
        0 0 30 16 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query2040 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2026 (by decide +kernel))
  · exact scalar047_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
