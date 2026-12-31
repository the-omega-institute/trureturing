/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch012.coefficient_0211_0211
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0211_0211 :
    rowColumnCheck integerGrams directData pair0211 211 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0211
    211 pair_query0211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0211
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0211
      3 16 3 16 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0211.permutations pair_query0211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0211
        211 211 130 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0211
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 16 16
        0 0 3 16 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 3 16
        130 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 16 3
        130 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1075 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 3 3
        0 0 16 3 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1075 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0211_0461 :
    rowColumnCheck integerGrams directData pair0211 461 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0461
    461 pair_query0461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0461
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0461
      3 16 7 20 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query0461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0461
        211 461 130 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0461
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 20 16
        4 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 7 16
        134 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0221 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 20 3
        134 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1079 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 7 3
        4 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0211_0692 :
    rowColumnCheck integerGrams directData pair0211 692 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0692
    692 pair_query0692.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0692
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0692
      3 16 11 21 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query0692.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0692
        211 692 130 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0692
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 21 16
        68 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 11 16
        198 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0222 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 21 3
        198 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 11 3
        68 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0211_0907 :
    rowColumnCheck integerGrams directData pair0211 907 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0907
    907 pair_query0907.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0907
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0907
      3 16 15 22 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query0907.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0907
        211 907 130 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0907
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 22 16
        64 1 3 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 15 16
        194 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0223 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 22 3
        194 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1087 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 15 3
        64 1 4 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0173 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0211_1298 :
    rowColumnCheck integerGrams directData pair0211 1298 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair1298
    1298 pair_query1298.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1298
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair1298
      3 16 23 33 0
      0 0 0 0
      pair_query0211.permutations pair_query1298.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair1298
        211 1298 130 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1298
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 33 16
        162 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query2227
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 23 16
        32 1 3 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 33 3
        32 1 30 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 33 23 3
        162 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1105 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0211_1340 :
    rowColumnCheck integerGrams directData pair0211 1340 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair1340
    1340 pair_query1340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1340
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair1340
      3 16 24 32 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0211.permutations pair_query1340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair1340
        211 1340 130 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1340
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 32 16
        170 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0225 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 24 16
        40 2 9 21 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0233 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 32 3
        40 2 24 18 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1096 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 24 3
        170 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1104 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0211_1381 :
    rowColumnCheck integerGrams directData pair0211 1381 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair1381
    1381 pair_query1381.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1381
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair1381
      3 16 25 31 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0211.permutations pair_query1381.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair1381
        211 1381 130 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1381
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 31 16
        42 2 9 25 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 25 16
        168 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 31 3
        168 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 25 3
        42 2 20 18 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0211_1421 :
    rowColumnCheck integerGrams directData pair0211 1421 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair1421
    1421 pair_query1421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1421
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair1421
      3 16 26 30 0
      0 0 0 0
      pair_query0211.permutations pair_query1421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair1421
        211 1421 130 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1421
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 30 16
        34 1 3 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 26 16
        160 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 30 3
        160 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 26 3
        34 1 20 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0813 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0211_1904 :
    rowColumnCheck integerGrams directData pair0211 1904 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair1904
    1904 pair_query1904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair1904
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair1904
      3 16 40 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query1904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair1904
        211 1904 130 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query1904
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 44 16
        1 1 3 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 40 16
        131 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0245 ordered_query2696
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 40 44 3
        131 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1112 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 40 3
        1 1 7 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0293 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0211_2129 :
    rowColumnCheck integerGrams directData pair0211 2129 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair2129
    2129 pair_query2129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair2129
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair2129
      3 16 50 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query2129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair2129
        211 2129 130 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query2129
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 54 16
        17 1 3 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 50 16
        147 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0255 ordered_query3366
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 50 54 3
        147 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1122 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 50 3
        17 1 7 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0293 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0211_2254 :
    rowColumnCheck integerGrams directData pair0211 2254 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair2254
    2254 pair_query2254.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair2254
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair2254
      3 16 60 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0211.permutations pair_query2254.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair2254
        211 2254 130 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query2254
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 64 16
        16 1 3 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 60 16
        146 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0265 ordered_query4036
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 60 64 3
        146 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1132 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 60 3
        16 1 7 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0293 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0212_0018 :
    rowColumnCheck integerGrams directData pair0212 18 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0018
      3 17 0 18 0
      0 0 0 0
      pair_query0212.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0018
        212 18 138 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 18 17
        128 1 10 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 0 17
        10 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 18 3
        10 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1139 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 0 3
        128 1 34 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_0085 :
    rowColumnCheck integerGrams directData pair0212 85 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0085
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0085
      3 17 1 19 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0212.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0085
        212 85 138 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 19 17
        136 1 30 34 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 1 17
        2 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 19 3
        2 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1140 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 1 3
        136 1 24 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0980 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0212_0147 :
    rowColumnCheck integerGrams directData pair0212 147 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0147
      3 17 2 16 0
      0 0 0 0
      pair_query0212.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0147
        212 147 138 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 16 17
        8 1 30 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 2 17
        130 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query0151
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 2 16 3
        130 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1141 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 2 3
        8 1 14 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_0212 :
    rowColumnCheck integerGrams directData pair0212 212 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0212
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0212
      3 17 3 17 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0212.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0212
        212 212 138 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 17 17
        0 0 3 17 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 3 17
        138 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 17 3
        138 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 3 3
        0 0 17 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1142 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0212_0401 :
    rowColumnCheck integerGrams directData pair0212 401 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0401
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0401
      3 17 6 20 0
      0 0 0 0
      pair_query0212.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0401
        212 401 138 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 20 17
        12 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 6 17
        134 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 20 3
        134 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 6 3
        12 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_0636 :
    rowColumnCheck integerGrams directData pair0212 636 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0636
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0636
      3 17 10 21 0
      0 0 0 0
      pair_query0212.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0636
        212 636 138 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 21 17
        76 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 10 17
        198 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 21 3
        198 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1149 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 10 3
        76 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_0855 :
    rowColumnCheck integerGrams directData pair0212 855 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair0855
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair0855
      3 17 14 22 0
      0 0 0 0
      pair_query0212.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair0855
        212 855 138 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 22 17
        72 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 14 17
        194 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query0955
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 14 22 3
        194 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1153 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 14 3
        72 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0212_1297 :
    rowColumnCheck integerGrams directData pair0212 1297 = true := by
  apply row_decoded_column integerGrams directData pair0212 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0212 pair1297
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0212 pair1297
      3 17 23 32 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0212.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0212 pair1297
        212 1297 138 2 9 10 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0212 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 32 17
        162 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query2161
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 23 17
        40 2 9 20 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 32 3
        40 2 25 18 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 32 23 3
        162 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1171 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
