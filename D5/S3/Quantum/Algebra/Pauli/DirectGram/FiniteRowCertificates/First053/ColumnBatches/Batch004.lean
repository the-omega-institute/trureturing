/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch004.coefficient_2176_2176
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2176_2176 :
    rowColumnCheck integerGrams directData pair2176 2176 = true := by
  apply row_decoded_column integerGrams directData pair2176 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2176 pair2176
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2176 pair2176
      53 56 53 56 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2176.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2176 pair2176
        2176 2176 96 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2176 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 56 56
        0 0 53 56 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 53 56
        96 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3607 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 56 53
        96 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 53 53
        0 0 56 53 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3805 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2176_2271 :
    rowColumnCheck integerGrams directData pair2176 2271 = true := by
  apply row_decoded_column integerGrams directData pair2176 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2176 pair2271
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2176 pair2271
      53 56 63 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2176.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2176 pair2271
        2176 2271 96 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2176 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 66 56
        1 1 26 39 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3614 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 66 63 56
        97 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3617 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 66 53
        97 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3815 ordered_query4475
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 63 53
        1 1 29 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1196 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2177_0043 :
    rowColumnCheck integerGrams directData pair2177 43 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0043
    43 pair_query0043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0043
      53 57 0 43 0
      0 0 0 0
      pair_query2177.permutations pair_query0043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0043
        2177 43 65 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0043
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 43 57
        81 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3551 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 0 57
        16 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 43 53
        16 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 0 53
        81 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_0300 :
    rowColumnCheck integerGrams directData pair2177 300 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0300
    300 pair_query0300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0300
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0300
      53 57 4 42 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2177.permutations pair_query0300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0300
        2177 300 65 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0300
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 42 57
        85 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3555 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 4 57
        20 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 42 53
        20 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3823 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 4 53
        85 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3861 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2177_0541 :
    rowColumnCheck integerGrams directData pair2177 541 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0541
    541 pair_query0541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0541
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0541
      53 57 8 41 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2177.permutations pair_query0541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0541
        2177 541 65 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0541
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 41 57
        21 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 8 57
        84 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 41 53
        84 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 8 53
        21 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2177_0763 :
    rowColumnCheck integerGrams directData pair2177 763 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0763
    763 pair_query0763.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0763
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0763
      53 57 12 37 0
      0 0 0 0
      pair_query2177.permutations pair_query0763.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0763
        2177 763 65 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0763
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 37 57
        17 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 12 57
        80 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 37 53
        80 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 12 53
        17 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_0818 :
    rowColumnCheck integerGrams directData pair2177 818 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0818
    818 pair_query0818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0818
      53 57 13 38 0
      0 0 0 0
      pair_query2177.permutations pair_query0818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0818
        2177 818 65 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0818
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 38 57
        25 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 38 13 57
        88 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3589 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 38 53
        88 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query2599
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 13 53
        25 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_0872 :
    rowColumnCheck integerGrams directData pair2177 872 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0872
    872 pair_query0872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0872
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0872
      53 57 14 39 0
      0 0 0 0
      pair_query2177.permutations pair_query0872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0872
        2177 872 65 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0872
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 39 57
        153 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 14 57
        216 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3590 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 39 53
        216 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 14 53
        153 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_0925 :
    rowColumnCheck integerGrams directData pair2177 925 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair0925
    925 pair_query0925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair0925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair0925
      53 57 15 40 0
      0 0 0 0
      pair_query2177.permutations pair_query0925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair0925
        2177 925 65 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query0925
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 40 57
        145 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 40 15 57
        208 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3591 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 40 53
        208 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query2733
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 15 53
        145 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_1265 :
    rowColumnCheck integerGrams directData pair2177 1265 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair1265
    1265 pair_query1265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair1265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair1265
      53 57 22 44 0
      0 0 0 0
      pair_query2177.permutations pair_query1265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair1265
        2177 1265 65 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query1265
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 44 57
        19 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 44 22 57
        82 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3595 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 44 53
        82 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query3001
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 22 53
        19 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_1553 :
    rowColumnCheck integerGrams directData pair2177 1553 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair1553
    1553 pair_query1553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair1553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair1553
      53 57 29 45 0
      0 0 0 0
      pair_query2177.permutations pair_query1553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair1553
        2177 1553 65 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query1553
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 45 57
        51 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 29 57
        114 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3596 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 45 53
        114 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 29 53
        51 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_1792 :
    rowColumnCheck integerGrams directData pair2177 1792 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair1792
    1792 pair_query1792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair1792
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair1792
      53 57 36 46 0
      0 0 0 0
      pair_query2177.permutations pair_query1792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair1792
        2177 1792 65 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query1792
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 46 57
        49 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3587 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 46 36 57
        112 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3597 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 46 53
        112 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query3135
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 36 53
        49 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_2084 :
    rowColumnCheck integerGrams directData pair2177 2084 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair2084
    2084 pair_query2084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair2084
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair2084
      53 57 47 63 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2177.permutations pair_query2084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair2084
        2177 2084 65 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query2084
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 63 57
        64 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 47 57
        1 1 26 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3614 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 63 53
        1 1 30 36 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 47 53
        64 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2177_2153 :
    rowColumnCheck integerGrams directData pair2177 2153 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair2153
    2153 pair_query2153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair2153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair2153
      53 57 51 62 0
      0 0 0 0
      pair_query2177.permutations pair_query2153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair2153
        2177 2153 65 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query2153
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 62 57
        68 1 38 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 51 57
        5 2 23 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 62 53
        5 2 24 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 51 53
        68 1 9 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0388 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_2167 :
    rowColumnCheck integerGrams directData pair2177 2167 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair2167
    2167 pair_query2167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair2167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair2167
      53 57 52 61 0
      0 0 0 0
      pair_query2177.permutations pair_query2167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair2167
        2177 2167 65 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query2167
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 61 57
        4 1 38 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 61 52 57
        69 2 23 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3612 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 61 53
        69 2 24 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query4140
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 52 53
        4 1 9 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0388 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2177_2177 :
    rowColumnCheck integerGrams directData pair2177 2177 = true := by
  apply row_decoded_column integerGrams directData pair2177 pair2177
    2177 pair_query2177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2177 pair2177
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2177 pair2177
      53 57 53 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2177.permutations pair_query2177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2177 pair2177
        2177 2177 65 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2177 pair_query2177
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 57 57
        0 0 53 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 57 53 57
        65 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3608 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 57 53
        65 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query3872
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 53 53
        0 0 57 53 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3872 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2178_0109 :
    rowColumnCheck integerGrams directData pair2178 109 = true := by
  apply row_decoded_column integerGrams directData pair2178 pair0109
    109 pair_query0109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2178 pair0109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2178 pair0109
      53 58 1 43 0
      0 0 0 0
      pair_query2178.permutations pair_query0109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2178 pair0109
        2178 109 73 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2178 pair_query0109
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 1 43 58
        89 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3552 ordered_query2939
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 1 58
        16 1 26 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 43 53
        16 1 11 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 43 1 53
        89 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3929 ordered_query0120
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2178_0362 :
    rowColumnCheck integerGrams directData pair2178 362 = true := by
  apply row_decoded_column integerGrams directData pair2178 pair0362
    362 pair_query0362.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2178 pair0362
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2178 pair0362
      53 58 5 42 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2178.permutations pair_query0362.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2178 pair0362
        2178 362 73 3 8 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2178 pair_query0362
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 42 58
        93 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3556 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 5 58
        20 2 23 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 42 53
        20 2 11 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3891 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 5 53
        93 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3928 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2178_0599 :
    rowColumnCheck integerGrams directData pair2178 599 = true := by
  apply row_decoded_column integerGrams directData pair2178 pair0599
    599 pair_query0599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2178 pair0599
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2178 pair0599
      53 58 9 41 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2178.permutations pair_query0599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2178 pair0599
        2178 599 73 3 8 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2178 pair_query0599
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 41 58
        29 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 9 58
        84 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 41 53
        84 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 9 53
        29 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2178_0764 :
    rowColumnCheck integerGrams directData pair2178 764 = true := by
  apply row_decoded_column integerGrams directData pair2178 pair0764
    764 pair_query0764.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2178 pair0764
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2178 pair0764
      53 58 12 38 0
      0 0 0 0
      pair_query2178.permutations pair_query0764.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2178 pair0764
        2178 764 73 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2178 pair_query0764
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 38 58
        17 1 16 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0661 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 38 12 58
        88 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3589 ordered_query0862
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 12 38 53
        88 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3898 ordered_query2599
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 12 53
        17 1 31 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1246 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
