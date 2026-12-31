/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch008.coefficient_2058_0991
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2058_0991 :
    rowColumnCheck integerGrams directData pair2058 991 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair0991
    991 pair_query0991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair0991
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair0991
      46 57 16 55 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2058.permutations pair_query0991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair0991
        2058 991 49 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query0991
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 55 57
        35 2 19 21 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 16 57
        18 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 55 46
        18 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 16 46
        35 2 24 8 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2058_1319 :
    rowColumnCheck integerGrams directData pair2058 1319 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1319
    1319 pair_query1319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1319
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1319
      46 57 23 54 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2058.permutations pair_query1319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1319
        2058 1319 49 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1319
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 54 57
        3 2 19 21 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3105 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 23 57
        50 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 54 46
        50 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 23 46
        3 2 24 8 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3873 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2058_1592 :
    rowColumnCheck integerGrams directData pair2058 1592 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1592
    1592 pair_query1592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1592
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1592
      46 57 30 47 0
      0 0 0 0
      pair_query2058.permutations pair_query1592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1592
        2058 1592 49 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1592
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 47 57
        1 1 19 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 30 57
        48 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 47 46
        48 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 30 46
        1 1 30 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1209 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1629 :
    rowColumnCheck integerGrams directData pair2058 1629 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1629
    1629 pair_query1629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1629
      46 57 31 48 0
      0 0 0 0
      pair_query2058.permutations pair_query1629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1629
        2058 1629 49 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1629
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 48 57
        9 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3113 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 48 31 57
        56 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3130 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 48 46
        56 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3850 ordered_query3262
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 31 46
        9 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1665 :
    rowColumnCheck integerGrams directData pair2058 1665 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1665
    1665 pair_query1665.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1665
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1665
      46 57 32 49 0
      0 0 0 0
      pair_query2058.permutations pair_query1665.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1665
        2058 1665 49 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1665
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 49 57
        137 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3114 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 32 57
        184 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3131 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 49 46
        184 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 32 46
        137 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1700 :
    rowColumnCheck integerGrams directData pair2058 1700 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1700
    1700 pair_query1700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1700
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1700
      46 57 33 50 0
      0 0 0 0
      pair_query2058.permutations pair_query1700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1700
        2058 1700 49 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1700
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 50 57
        129 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 33 57
        176 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3132 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 50 46
        176 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 33 46
        129 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1734 :
    rowColumnCheck integerGrams directData pair2058 1734 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1734
    1734 pair_query1734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1734
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1734
      46 57 34 51 0
      0 0 0 0
      pair_query2058.permutations pair_query1734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1734
        2058 1734 49 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1734
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 51 57
        5 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 34 57
        52 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3133 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 51 46
        52 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3853 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 34 46
        5 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1767 :
    rowColumnCheck integerGrams directData pair2058 1767 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1767
    1767 pair_query1767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1767
      46 57 35 52 0
      0 0 0 0
      pair_query2058.permutations pair_query1767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1767
        2058 1767 49 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1767
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 52 57
        69 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 52 35 57
        116 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3134 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 52 46
        116 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3854 ordered_query3530
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 35 46
        69 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1799 :
    rowColumnCheck integerGrams directData pair2058 1799 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1799
    1799 pair_query1799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1799
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1799
      46 57 36 53 0
      0 0 0 0
      pair_query2058.permutations pair_query1799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1799
        2058 1799 49 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1799
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 53 57
        65 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 53 36 57
        112 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3135 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 53 46
        112 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query3597
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 36 46
        65 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_1842 :
    rowColumnCheck integerGrams directData pair2058 1842 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair1842
    1842 pair_query1842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair1842
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair1842
      46 57 37 66 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2058.permutations pair_query1842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair1842
        2058 1842 49 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query1842
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 66 57
        32 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 37 57
        17 1 29 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3148 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 66 46
        17 1 30 39 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 37 46
        32 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2058_2023 :
    rowColumnCheck integerGrams directData pair2058 2023 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair2023
    2023 pair_query2023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair2023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair2023
      46 57 44 65 0
      0 0 0 0
      pair_query2058.permutations pair_query2023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair2023
        2058 2023 49 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query2023
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 65 57
        34 1 37 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 44 57
        19 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 65 46
        19 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 44 46
        34 1 9 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_2044 :
    rowColumnCheck integerGrams directData pair2058 2044 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair2044
    2044 pair_query2044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair2044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair2044
      46 57 45 64 0
      0 0 0 0
      pair_query2058.permutations pair_query2044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair2044
        2058 2044 49 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query2044
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 64 57
        2 1 37 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 45 57
        51 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 64 46
        51 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 45 46
        2 1 9 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2058_2058 :
    rowColumnCheck integerGrams directData pair2058 2058 = true := by
  apply row_decoded_column integerGrams directData pair2058 pair2058
    2058 pair_query2058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2058 pair2058
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2058 pair2058
      46 57 46 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2058.permutations pair_query2058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2058 pair2058
        2058 2058 49 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2058 pair_query2058
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 57 57
        0 0 46 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 46 57
        49 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3139 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 57 46
        49 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 46 46
        0 0 57 46 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3865 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2059_0122 :
    rowColumnCheck integerGrams directData pair2059 122 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair0122
    122 pair_query0122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair0122
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair0122
      46 58 1 56 0
      0 0 0 0
      pair_query2059.permutations pair_query0122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair0122
        2059 122 57 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query0122
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 1 56 58
        41 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3083 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 1 58
        16 1 39 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 56 46
        16 1 11 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 1 46
        41 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query0113
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2059_1041 :
    rowColumnCheck integerGrams directData pair2059 1041 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1041
    1041 pair_query1041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1041
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1041
      46 58 17 55 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2059.permutations pair_query1041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1041
        2059 1041 57 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1041
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 55 58
        43 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 17 58
        18 2 27 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 55 46
        18 2 11 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 17 46
        43 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2059_1362 :
    rowColumnCheck integerGrams directData pair2059 1362 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1362
    1362 pair_query1362.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1362
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1362
      46 58 24 54 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2059.permutations pair_query1362.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1362
        2059 1362 57 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1362
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 54 58
        11 3 13 15 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3106 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 24 58
        50 2 27 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 54 46
        50 2 11 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 24 46
        11 3 16 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3940 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2059_1593 :
    rowColumnCheck integerGrams directData pair2059 1593 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1593
    1593 pair_query1593.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1593
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1593
      46 58 30 48 0
      0 0 0 0
      pair_query2059.permutations pair_query1593.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1593
        2059 1593 57 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1593
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 48 58
        1 1 19 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 48 30 58
        56 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3130 ordered_query2068
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 30 48 46
        56 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3916 ordered_query3262
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 30 46
        1 1 31 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1249 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2059_1628 :
    rowColumnCheck integerGrams directData pair2059 1628 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1628
    1628 pair_query1628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1628
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1628
      46 58 31 47 0
      0 0 0 0
      pair_query2059.permutations pair_query1628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1628
        2059 1628 57 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1628
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 47 58
        9 2 16 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3113 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 31 58
        48 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 47 46
        48 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 31 46
        9 2 25 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2059_1666 :
    rowColumnCheck integerGrams directData pair2059 1666 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1666
    1666 pair_query1666.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1666
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1666
      46 58 32 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2059.permutations pair_query1666.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1666
        2059 1666 57 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1666
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 50 58
        137 2 16 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3114 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 32 58
        176 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3132 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 50 46
        176 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3918 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 32 46
        137 2 26 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2059_1699 :
    rowColumnCheck integerGrams directData pair2059 1699 = true := by
  apply row_decoded_column integerGrams directData pair2059 pair1699
    1699 pair_query1699.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2059 pair1699
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2059 pair1699
      46 58 33 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2059.permutations pair_query1699.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2059 pair1699
        2059 1699 57 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2059 pair_query1699
        holo_map057 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 49 58
        129 2 16 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 33 58
        184 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3131 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 49 46
        184 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3919 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 33 46
        129 2 27 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
