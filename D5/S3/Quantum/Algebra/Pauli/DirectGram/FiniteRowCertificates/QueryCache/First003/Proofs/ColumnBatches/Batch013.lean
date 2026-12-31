/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch013.coefficient_0212_1341
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0212_1341 :
    rowColumnCheck integerGrams directData pair0212 1341 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1341
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair1341
      3 17 24 33 0
      0 0 0 0
      pair_query0212.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair1341
        212 1341 138 2 9 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 33 17
        170 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 24 17
        32 1 3 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 33 3
        32 1 31 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 24 3
        170 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1172 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_1380 :
    rowColumnCheck integerGrams directData pair0212 1380 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1380
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair1380
      3 17 25 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0212.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair1380
        212 1380 138 2 9 11 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 30 17
        42 2 9 24 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0226 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 25 17
        160 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1692
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 25 30 3
        160 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1164 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 25 3
        42 2 21 18 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0212_1422 :
    rowColumnCheck integerGrams directData pair0212 1422 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1422
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair1422
      3 17 26 31 0
      0 0 0 0
      pair_query0212.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair1422
        212 1422 138 2 9 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 31 17
        34 1 3 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 26 17
        168 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 31 3
        168 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 26 3
        34 1 21 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_1877 :
    rowColumnCheck integerGrams directData pair0212 1877 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1877
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair1877
      3 17 39 44 0
      0 0 0 0
      pair_query0212.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair1877
        212 1877 138 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 44 17
        9 2 9 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 39 17
        131 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query2630
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 39 44 3
        131 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1178 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 39 3
        9 2 5 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1183 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_2112 :
    rowColumnCheck integerGrams directData pair0212 2112 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair2112
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair2112
      3 17 49 54 0
      0 0 0 0
      pair_query0212.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair2112
        212 2112 138 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 54 17
        25 2 9 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 49 17
        147 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query3300
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 49 54 3
        147 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1188 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 49 3
        25 2 5 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1193 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_2247 :
    rowColumnCheck integerGrams directData pair0212 2247 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair2247
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair2247
      3 17 59 64 0
      0 0 0 0
      pair_query0212.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair2247
        212 2247 138 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 59 64 17
        24 2 9 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0260 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 59 17
        146 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query3970
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 59 64 3
        146 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1198 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 59 3
        24 2 5 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1203 ordered_query3956
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_0017 :
    rowColumnCheck integerGrams directData pair0213 17 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0017
    17 pair_query0017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0017
      3 18 0 17 0
      0 0 0 0
      pair_query0213.permutations pair_query0017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0017
        213 17 10 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0017
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 17 18
        128 1 10 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 0 18
        138 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 17 3
        138 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1206 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 0 3
        128 1 24 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0960 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_0082 :
    rowColumnCheck integerGrams directData pair0213 82 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0082
    82 pair_query0082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0082
      3 18 1 16 0
      0 0 0 0
      pair_query0213.permutations pair_query0082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0082
        213 82 10 2 9 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0082
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 16 18
        136 1 30 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 1 18
        130 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 16 3
        130 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 1 3
        136 1 14 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_0150 :
    rowColumnCheck integerGrams directData pair0213 150 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0150
    150 pair_query0150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0150
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0150
      3 18 2 19 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0213.permutations pair_query0150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0150
        213 150 10 2 9 8 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0150
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 19 18
        8 1 30 34 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0203 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 2 18
        2 1 3 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 19 3
        2 1 12 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 2 3
        8 1 24 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0980 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0213_0213 :
    rowColumnCheck integerGrams directData pair0213 213 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0213
    213 pair_query0213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0213
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0213
      3 18 3 18 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0213.permutations pair_query0213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0213
        213 213 10 2 9 9 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0213
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 18 18
        0 0 3 18 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 3 18
        10 2 9 9 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 18 3
        10 2 18 18 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 3 3
        0 0 18 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1209 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0213_0340 :
    rowColumnCheck integerGrams directData pair0213 340 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0340
    340 pair_query0340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0340
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0340
      3 18 5 20 0
      0 0 0 0
      pair_query0213.permutations pair_query0340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0340
        213 340 10 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0340
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 20 18
        140 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 5 18
        134 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 20 3
        134 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1211 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 5 3
        140 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_0579 :
    rowColumnCheck integerGrams directData pair0213 579 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0579
    579 pair_query0579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0579
      3 18 9 21 0
      0 0 0 0
      pair_query0213.permutations pair_query0579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0579
        213 579 10 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0579
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 21 18
        204 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 9 18
        198 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 21 3
        198 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 9 3
        204 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1227 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_0802 :
    rowColumnCheck integerGrams directData pair0213 802 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair0802
    802 pair_query0802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair0802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair0802
      3 18 13 22 0
      0 0 0 0
      pair_query0213.permutations pair_query0802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair0802
        213 802 10 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query0802
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 22 18
        200 2 9 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 13 18
        194 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 22 3
        194 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1219 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 13 3
        200 2 2 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_1296 :
    rowColumnCheck integerGrams directData pair0213 1296 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair1296
    1296 pair_query1296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1296
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair1296
      3 18 23 31 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0213.permutations pair_query1296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair1296
        213 1296 10 2 9 10 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1296
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 31 18
        162 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0224 ordered_query2095
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 23 18
        168 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0232 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 31 3
        168 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1229 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 31 23 3
        162 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1237 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0213_1338 :
    rowColumnCheck integerGrams directData pair0213 1338 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair1338
    1338 pair_query1338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1338
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair1338
      3 18 24 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0213.permutations pair_query1338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair1338
        213 1338 10 2 9 11 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1338
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 30 18
        170 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 24 18
        160 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1626
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 24 30 3
        160 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1230 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 24 3
        170 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0213_1383 :
    rowColumnCheck integerGrams directData pair0213 1383 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair1383
    1383 pair_query1383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1383
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair1383
      3 18 25 33 0
      0 0 0 0
      pair_query0213.permutations pair_query1383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair1383
        213 1383 10 2 9 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1383
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 33 18
        42 2 9 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query2229
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 25 18
        32 1 3 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 33 3
        32 1 32 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 33 25 3
        42 2 22 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1239 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_1423 :
    rowColumnCheck integerGrams directData pair0213 1423 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair1423
    1423 pair_query1423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1423
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair1423
      3 18 26 32 0
      0 0 0 0
      pair_query0213.permutations pair_query1423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair1423
        213 1423 10 2 9 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1423
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 32 18
        34 1 3 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 26 18
        40 2 9 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 32 3
        40 2 26 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1232 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 26 3
        34 1 22 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_1849 :
    rowColumnCheck integerGrams directData pair0213 1849 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair1849
    1849 pair_query1849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair1849
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair1849
      3 18 38 44 0
      0 0 0 0
      pair_query0213.permutations pair_query1849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair1849
        213 1849 10 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query1849
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 44 18
        137 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 38 18
        131 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 44 3
        131 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1244 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 38 3
        137 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1250 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0213_2094 :
    rowColumnCheck integerGrams directData pair0213 2094 = true := by
  apply row_decoded_column integerGrams directData pair0213 pair2094
    2094 pair_query2094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0213 pair2094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0213 pair2094
      3 18 48 54 0
      0 0 0 0
      pair_query0213.permutations pair_query2094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0213 pair2094
        213 2094 10 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0213 pair_query2094
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 54 18
        153 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 48 18
        147 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query3234
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 48 54 3
        147 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1254 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 48 3
        153 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
