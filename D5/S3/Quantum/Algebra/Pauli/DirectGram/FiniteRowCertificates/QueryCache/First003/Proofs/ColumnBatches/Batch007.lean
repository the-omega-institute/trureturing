/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch007.coefficient_0205_0271
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0205_0271 :
    rowColumnCheck integerGrams directData pair0205 271 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair0271
    271 pair_query0271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0271
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair0271
      3 10 4 13 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0205.permutations pair_query0271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair0271
        205 271 76 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0271
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 13 10
        132 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 4 10
        200 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 13 3
        200 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 4 3
        132 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0205_0332 :
    rowColumnCheck integerGrams directData pair0205 332 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0332
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair0332
      3 10 5 12 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0205.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair0332
        205 332 76 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 12 10
        140 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 5 10
        192 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 12 3
        192 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 5 3
        140 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0205_0396 :
    rowColumnCheck integerGrams directData pair0205 396 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0396
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair0396
      3 10 6 15 0
      0 0 0 0
      pair_query0205.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair0396
        205 396 76 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 15 10
        12 2 9 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 6 10
        64 1 3 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 15 3
        64 1 22 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 6 3
        12 2 22 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_0455 :
    rowColumnCheck integerGrams directData pair0205 455 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair0455
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair0455
      3 10 7 14 0
      0 0 0 0
      pair_query0205.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair0455
        205 455 76 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 14 10
        4 1 3 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 7 10
        72 2 9 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 14 3
        72 2 22 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 7 3
        4 1 22 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_1007 :
    rowColumnCheck integerGrams directData pair0205 1007 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair1007
      3 10 17 21 0
      0 0 0 0
      pair_query0205.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair1007
        205 1007 76 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 21 10
        138 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query1417
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 17 10
        198 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 21 3
        198 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 21 17 3
        138 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0691 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_1336 :
    rowColumnCheck integerGrams directData pair0205 1336 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1336
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair1336
      3 10 24 28 0
      0 0 0 0
      pair_query0205.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair1336
        205 1336 76 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 28 10
        170 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query1886
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 24 10
        230 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query1618
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 24 28 3
        230 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0694 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 28 24 3
        170 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0698 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_1616 :
    rowColumnCheck integerGrams directData pair0205 1616 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1616
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair1616
      3 10 31 35 0
      0 0 0 0
      pair_query0205.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair1616
        205 1616 76 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 35 10
        168 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query2355
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 31 10
        228 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query2087
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 31 35 3
        228 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0701 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 35 31 3
        168 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0705 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_1847 :
    rowColumnCheck integerGrams directData pair0205 1847 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair1847
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair1847
      3 10 38 42 0
      0 0 0 0
      pair_query0205.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair1847
        205 1847 76 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 42 10
        137 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query2824
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 38 10
        197 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query2556
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 38 42 3
        197 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0708 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 42 38 3
        137 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0712 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_2092 :
    rowColumnCheck integerGrams directData pair0205 2092 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair2092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair2092
      3 10 48 52 0
      0 0 0 0
      pair_query0205.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair2092
        205 2092 76 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 52 10
        153 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query3494
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 48 10
        213 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query3226
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 48 52 3
        213 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0718 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 52 48 3
        153 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0722 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0205_2237 :
    rowColumnCheck integerGrams directData pair0205 2237 = true := by
  apply row_decoded_column integerGrams directData pair0205 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0205 pair2237
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0205 pair2237
      3 10 58 62 0
      0 0 0 0
      pair_query0205.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0205 pair2237
        205 2237 76 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0205 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 58 62 10
        152 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0259 ordered_query4164
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 58 10
        212 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query3896
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 58 62 3
        212 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0728 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 62 58 3
        152 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0732 ordered_query3889
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0206_0008 :
    rowColumnCheck integerGrams directData pair0206 8 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0008
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0008
      3 11 0 8 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0206.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0008
        206 8 68 1 3 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 8 11
        128 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 0 11
        196 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0209 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 8 3
        196 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 0 3
        128 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0206_0075 :
    rowColumnCheck integerGrams directData pair0206 75 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0075
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0075
      3 11 1 9 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0206.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0075
        206 75 68 1 3 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 9 11
        136 1 30 22 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 1 11
        204 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 9 3
        204 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 1 3
        136 1 32 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0206_0141 :
    rowColumnCheck integerGrams directData pair0206 141 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0141
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0141
      3 11 2 10 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0206.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0141
        206 141 68 1 3 2 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 10 11
        8 1 30 22 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0681
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 2 11
        76 2 9 8 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 10 3
        76 2 19 18 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0739 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 10 2 3
        8 1 32 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0747 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0206_0206 :
    rowColumnCheck integerGrams directData pair0206 206 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0206
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0206
      3 11 3 11 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0206.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0206
        206 206 68 1 3 3 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 11 11
        0 0 3 11 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0748
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 3 11
        68 1 3 3 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 11 3
        68 1 13 13 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 11 3 3
        0 0 11 3 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0748 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0740 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0206_0270 :
    rowColumnCheck integerGrams directData pair0206 270 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0270
      3 11 4 12 0
      0 0 0 0
      pair_query0206.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0270
        206 270 68 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 12 11
        132 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0815
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 4 11
        192 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 12 3
        192 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 12 4 3
        132 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0749 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0206_0333 :
    rowColumnCheck integerGrams directData pair0206 333 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0333
      3 11 5 13 0
      0 0 0 0
      pair_query0206.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0333
        206 333 68 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 13 11
        140 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0882
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 5 11
        200 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 13 3
        200 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 13 5 3
        140 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0750 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0206_0395 :
    rowColumnCheck integerGrams directData pair0206 395 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0395
      3 11 6 14 0
      0 0 0 0
      pair_query0206.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0395
        206 395 68 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 14 11
        12 2 9 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0949
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 6 11
        72 2 9 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 14 3
        72 2 23 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 14 6 3
        12 2 23 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0751 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0206_0456 :
    rowColumnCheck integerGrams directData pair0206 456 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0456
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0456
      3 11 7 15 0
      0 0 0 0
      pair_query0206.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0456
        206 456 68 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 15 11
        4 1 3 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query1016
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 7 11
        64 1 3 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 15 3
        64 1 23 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0744 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 15 7 3
        4 1 23 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0752 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0933 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0206_0957 :
    rowColumnCheck integerGrams directData pair0206 957 = true := by
  apply row_decoded_column integerGrams directData pair0206 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0206 pair0957
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0206 pair0957
      3 11 16 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0206.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0206 pair0957
        206 957 68 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0206 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 21 11
        130 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1418
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 16 11
        198 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1083
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 16 21 3
        198 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0753 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 21 16 3
        130 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0758 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
