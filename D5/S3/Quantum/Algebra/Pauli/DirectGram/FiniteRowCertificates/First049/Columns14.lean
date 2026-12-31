/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns14
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2114_1879 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Columns14.coefficient_2114_1879
   digest: Exact coefficient_2114_1879 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2114_1879 :
    rowColumnCheck integerGrams directData pair2114 1879 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair1879
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair1879
      49 56 39 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2114.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair1879
        2114 1879 168 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 46 56
        16 1 22 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 39 56
        184 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 46 49
        184 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3791 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 39 49
        16 1 29 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2114_2114 :
    rowColumnCheck integerGrams directData pair2114 2114 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair2114
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair2114
      49 56 49 56 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2114.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair2114
        2114 2114 168 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 56 56
        0 0 49 56 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 49 56
        168 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 56 49
        168 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 49 49
        0 0 56 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3801 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2114_2249 :
    rowColumnCheck integerGrams directData pair2114 2249 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair2249
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair2249
      49 56 59 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2114.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair2249
        2114 2249 168 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 66 56
        1 1 22 39 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 59 56
        169 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3349 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 66 49
        169 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3811 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 59 49
        1 1 29 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2115_0039 :
    rowColumnCheck integerGrams directData pair2115 39 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0039
    39 pair_query0039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0039
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0039
      49 57 0 39 0
      0 0 0 0
      pair_query2115.permutations pair_query0039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0039
        2115 39 137 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0039
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 39 57
        153 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 0 57
        16 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 39 49
        16 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 0 49
        153 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0106 :
    rowColumnCheck integerGrams directData pair2115 106 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0106
    106 pair_query0106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0106
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0106
      49 57 1 40 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2115.permutations pair_query0106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0106
        2115 106 137 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0106
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 40 57
        145 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 1 57
        24 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 40 49
        24 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 1 49
        145 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2115_0168 :
    rowColumnCheck integerGrams directData pair2115 168 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0168
    168 pair_query0168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0168
      49 57 2 37 0
      0 0 0 0
      pair_query2115.permutations pair_query0168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0168
        2115 168 137 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0168
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 37 57
        17 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 2 57
        152 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 37 49
        152 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 2 49
        17 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0233 :
    rowColumnCheck integerGrams directData pair2115 233 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0233
    233 pair_query0233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0233
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0233
      49 57 3 38 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2115.permutations pair_query0233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0233
        2115 233 137 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0233
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 38 57
        25 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 3 57
        144 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 38 49
        144 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3822 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 3 49
        25 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3857 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2115_0422 :
    rowColumnCheck integerGrams directData pair2115 422 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0422
    422 pair_query0422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0422
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0422
      49 57 6 41 0
      0 0 0 0
      pair_query2115.permutations pair_query0422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0422
        2115 422 137 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0422
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 41 57
        21 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 6 57
        156 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 41 49
        156 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 6 49
        21 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0657 :
    rowColumnCheck integerGrams directData pair2115 657 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0657
    657 pair_query0657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0657
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0657
      49 57 10 42 0
      0 0 0 0
      pair_query2115.permutations pair_query0657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0657
        2115 657 137 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0657
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 42 57
        85 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 10 57
        220 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 42 49
        220 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 10 49
        85 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0876 :
    rowColumnCheck integerGrams directData pair2115 876 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0876
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0876
      49 57 14 43 0
      0 0 0 0
      pair_query2115.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0876
        2115 876 137 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 43 57
        81 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 14 57
        216 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 43 49
        216 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 14 49
        81 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_1079 :
    rowColumnCheck integerGrams directData pair2115 1079 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair1079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair1079
      49 57 18 44 0
      0 0 0 0
      pair_query2115.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair1079
        2115 1079 137 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 44 57
        19 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 18 57
        154 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 44 49
        154 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 18 49
        19 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_1395 :
    rowColumnCheck integerGrams directData pair2115 1395 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair1395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair1395
      49 57 25 45 0
      0 0 0 0
      pair_query2115.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair1395
        2115 1395 137 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 45 57
        51 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 25 57
        186 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 45 49
        186 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 25 49
        51 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
