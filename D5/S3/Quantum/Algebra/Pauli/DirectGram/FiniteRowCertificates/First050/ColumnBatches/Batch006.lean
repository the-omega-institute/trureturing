/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch006.coefficient_2131_1106
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2131_1106 :
    rowColumnCheck integerGrams directData pair2131 1106 = true := by
  apply row_decoded_column integerGrams directData pair2131 pair1106
    1106 pair_query1106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1106
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2131 pair1106
      50 56 19 23 0
      0 0 0 0
      pair_query2131.permutations pair_query1106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2131 pair1106
        2131 1106 160 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2131 pair_query1106
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 23 56
        19 2 13 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 19 56
        179 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 23 50
        179 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 19 50
        19 2 19 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2131_1906 :
    rowColumnCheck integerGrams directData pair2131 1906 = true := by
  apply row_decoded_column integerGrams directData pair2131 pair1906
    1906 pair_query1906.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair1906
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2131 pair1906
      50 56 40 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2131.permutations pair_query1906.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2131 pair1906
        2131 1906 160 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2131 pair_query1906
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 46 56
        16 1 23 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 40 56
        176 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3396 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 46 50
        176 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3792 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 40 50
        16 1 29 33 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1193 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2131_2131 :
    rowColumnCheck integerGrams directData pair2131 2131 = true := by
  apply row_decoded_column integerGrams directData pair2131 pair2131
    2131 pair_query2131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair2131
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2131 pair2131
      50 56 50 56 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2131.permutations pair_query2131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2131 pair2131
        2131 2131 160 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2131 pair_query2131
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 56 56
        0 0 50 56 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 50 56
        160 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 56 50
        160 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 50 50
        0 0 56 50 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3802 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2131_2256 :
    rowColumnCheck integerGrams directData pair2131 2256 = true := by
  apply row_decoded_column integerGrams directData pair2131 pair2256
    2256 pair_query2256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2131 pair2256
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2131 pair2256
      50 56 60 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2131.permutations pair_query2256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2131 pair2256
        2131 2256 160 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2131 pair_query2256
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 66 56
        1 1 23 39 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3410 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 60 56
        161 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3416 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 66 50
        161 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3812 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 60 50
        1 1 29 33 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1193 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2132_0040 :
    rowColumnCheck integerGrams directData pair2132 40 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0040
      50 57 0 40 0
      0 0 0 0
      pair_query2132.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0040
        2132 40 129 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 40 57
        145 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 0 57
        16 1 23 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0920 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 40 50
        16 1 10 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 0 50
        145 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_0105 :
    rowColumnCheck integerGrams directData pair2132 105 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0105
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0105
      50 57 1 39 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2132.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0105
        2132 105 129 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 39 57
        153 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3351 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 1 57
        24 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 39 50
        24 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3820 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 1 50
        153 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3858 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2132_0169 :
    rowColumnCheck integerGrams directData pair2132 169 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0169
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0169
      50 57 2 38 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2132.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0169
        2132 169 129 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 38 57
        25 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 2 57
        152 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 38 50
        152 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 2 50
        25 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2132_0232 :
    rowColumnCheck integerGrams directData pair2132 232 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0232
      50 57 3 37 0
      0 0 0 0
      pair_query2132.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0232
        2132 232 129 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 37 57
        17 1 13 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 3 57
        144 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 37 50
        144 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 3 50
        17 1 30 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_0482 :
    rowColumnCheck integerGrams directData pair2132 482 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0482
      50 57 7 41 0
      0 0 0 0
      pair_query2132.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0482
        2132 482 129 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 41 57
        21 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 7 57
        148 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 41 50
        148 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 7 50
        21 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_0713 :
    rowColumnCheck integerGrams directData pair2132 713 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0713
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0713
      50 57 11 42 0
      0 0 0 0
      pair_query2132.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0713
        2132 713 129 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 42 57
        85 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3361 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 11 57
        212 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 42 50
        212 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 11 50
        85 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_0928 :
    rowColumnCheck integerGrams directData pair2132 928 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair0928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair0928
      50 57 15 43 0
      0 0 0 0
      pair_query2132.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair0928
        2132 928 129 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 43 57
        81 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 15 57
        208 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 43 50
        208 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 15 50
        81 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_1127 :
    rowColumnCheck integerGrams directData pair2132 1127 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1127
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair1127
      50 57 19 44 0
      0 0 0 0
      pair_query2132.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair1127
        2132 1127 129 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 44 57
        19 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 19 57
        146 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 44 50
        146 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 19 50
        19 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_1436 :
    rowColumnCheck integerGrams directData pair2132 1436 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1436
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair1436
      50 57 26 45 0
      0 0 0 0
      pair_query2132.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair1436
        2132 1436 129 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 45 57
        51 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3376 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 26 57
        178 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 45 50
        178 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 26 50
        51 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_1696 :
    rowColumnCheck integerGrams directData pair2132 1696 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair1696
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair1696
      50 57 33 46 0
      0 0 0 0
      pair_query2132.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair1696
        2132 1696 129 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 46 57
        49 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3383 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 33 57
        176 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 46 50
        176 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 33 50
        49 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_2081 :
    rowColumnCheck integerGrams directData pair2132 2081 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2081
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair2081
      50 57 47 60 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2132.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair2081
        2132 2081 129 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 60 57
        128 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 47 57
        1 1 23 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 60 50
        1 1 30 33 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 47 50
        128 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2132_2099 :
    rowColumnCheck integerGrams directData pair2132 2099 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair2099
      50 57 48 59 0
      0 0 0 0
      pair_query2132.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair2099
        2132 2099 129 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 59 57
        136 1 38 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 48 57
        9 2 23 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 59 50
        9 2 24 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 48 50
        136 1 9 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0388 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_2116 :
    rowColumnCheck integerGrams directData pair2132 2116 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair2116
      50 57 49 58 0
      0 0 0 0
      pair_query2132.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair2116
        2132 2116 129 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 58 57
        8 1 38 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 49 57
        137 2 23 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3408 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 58 50
        137 2 24 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 49 50
        8 1 9 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0388 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2132_2132 :
    rowColumnCheck integerGrams directData pair2132 2132 = true := by
  apply row_decoded_column integerGrams directData pair2132 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2132 pair2132
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2132 pair2132
      50 57 50 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2132.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2132 pair2132
        2132 2132 129 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2132 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 57 57
        0 0 50 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 50 57
        129 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 57 50
        129 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 50 50
        0 0 57 50 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3869 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2133_0039 :
    rowColumnCheck integerGrams directData pair2133 39 = true := by
  apply row_decoded_column integerGrams directData pair2133 pair0039
    39 pair_query0039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2133 pair0039
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2133 pair0039
      50 58 0 39 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2133.permutations pair_query0039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2133 pair0039
        2133 39 137 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2133 pair_query0039
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 39 58
        145 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 0 58
        24 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3389 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 39 50
        24 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3886 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 0 50
        145 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2133_0106 :
    rowColumnCheck integerGrams directData pair2133 106 = true := by
  apply row_decoded_column integerGrams directData pair2133 pair0106
    106 pair_query0106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2133 pair0106
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2133 pair0106
      50 58 1 40 0
      0 0 0 0
      pair_query2133.permutations pair_query0106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2133 pair0106
        2133 106 137 2 13 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2133 pair_query0106
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 40 58
        153 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 1 58
        16 1 23 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0921 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 40 50
        16 1 11 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 1 50
        153 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
