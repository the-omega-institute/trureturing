/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch010.coefficient_0519_0216
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0519_0216 :
    rowColumnCheck integerGrams directData pair0519 216 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0216
    216 pair_query0216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0216
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0216
      8 19 3 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0519.permutations pair_query0216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0216
        519 216 198 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0216
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 21 19
        196 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 3 19
        2 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 21 8
        2 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 3 8
        196 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0519_0463 :
    rowColumnCheck integerGrams directData pair0519 463 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0463
    463 pair_query0463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0463
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0463
      8 19 7 22 0
      0 0 0 0
      pair_query0519.permutations pair_query0463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0463
        519 463 198 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0463
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 22 19
        192 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 7 19
        6 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 22 8
        6 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 7 8
        192 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0519 :
    rowColumnCheck integerGrams directData pair0519 519 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0519
    519 pair_query0519.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0519
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0519
      8 19 8 19 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0519.permutations pair_query0519.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0519
        519 519 198 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0519
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 19 19
        0 0 8 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 8 19
        198 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 19 8
        198 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1281 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 8 8
        0 0 19 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1281 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0519_0576 :
    rowColumnCheck integerGrams directData pair0519 576 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0576
    576 pair_query0576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0576
      8 19 9 18 0
      0 0 0 0
      pair_query0519.permutations pair_query0576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0576
        519 576 198 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0576
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 18 19
        8 1 2 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 9 19
        206 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 18 8
        206 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 9 8
        8 1 34 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0632 :
    rowColumnCheck integerGrams directData pair0519 632 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0632
    632 pair_query0632.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0632
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0632
      8 19 10 17 0
      0 0 0 0
      pair_query0519.permutations pair_query0632.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0632
        519 632 198 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0632
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 17 19
        136 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 10 19
        78 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 17 8
        78 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 10 8
        136 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0687 :
    rowColumnCheck integerGrams directData pair0519 687 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0687
    687 pair_query0687.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0687
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0687
      8 19 11 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0519.permutations pair_query0687.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0687
        519 687 198 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0687
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 16 19
        128 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 11 19
        70 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 16 8
        70 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 11 8
        128 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0519_0905 :
    rowColumnCheck integerGrams directData pair0519 905 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0905
    905 pair_query0905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0905
      8 19 15 20 0
      0 0 0 0
      pair_query0519.permutations pair_query0905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0905
        519 905 198 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0905
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 20 19
        132 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 15 19
        66 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 20 8
        66 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 15 8
        132 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_1426 :
    rowColumnCheck integerGrams directData pair0519 1426 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair1426
    1426 pair_query1426.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1426
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair1426
      8 19 26 35 0
      0 0 0 0
      pair_query0519.permutations pair_query1426.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair1426
        519 1426 198 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1426
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 35 19
        230 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query2364
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 26 19
        32 1 5 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 35 8
        32 1 33 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 35 26 8
        230 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1308 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_1503 :
    rowColumnCheck integerGrams directData pair0519 1503 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair1503
    1503 pair_query1503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1503
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair1503
      8 19 28 33 0
      0 0 0 0
      pair_query0519.permutations pair_query1503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair1503
        519 1503 198 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1503
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 33 19
        34 1 5 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 28 19
        228 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 33 8
        228 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1301 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 28 8
        34 1 23 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0022 :
    rowColumnCheck integerGrams directData pair0520 22 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0022
    22 pair_query0022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0022
      8 20 0 22 0
      0 0 0 0
      pair_query0520.permutations pair_query0022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0022
        520 22 66 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0022
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 22 20
        68 1 10 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 0 20
        6 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 22 8
        6 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 0 8
        68 1 24 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0960 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0279 :
    rowColumnCheck integerGrams directData pair0520 279 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0279
    279 pair_query0279.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0279
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0279
      8 20 4 21 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0520.permutations pair_query0279.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0279
        520 279 66 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0279
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 21 20
        64 1 20 24 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 4 20
        2 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 21 8
        2 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 4 8
        64 1 34 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0520_0520 :
    rowColumnCheck integerGrams directData pair0520 520 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0520
    520 pair_query0520.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0520
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0520
      8 20 8 20 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0520.permutations pair_query0520.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0520
        520 520 66 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0520
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 20 20
        0 0 8 20 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 8 20
        66 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 20 8
        66 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 8 8
        0 0 20 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1348 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0520_0742 :
    rowColumnCheck integerGrams directData pair0520 742 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0742
    742 pair_query0742.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0742
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0742
      8 20 12 16 0
      0 0 0 0
      pair_query0520.permutations pair_query0742.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0742
        520 742 66 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0742
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 16 20
        4 1 20 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 12 20
        70 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 16 8
        70 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 12 8
        4 1 14 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0797 :
    rowColumnCheck integerGrams directData pair0520 797 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0797
    797 pair_query0797.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0797
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0797
      8 20 13 17 0
      0 0 0 0
      pair_query0520.permutations pair_query0797.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0797
        520 797 66 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0797
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 17 20
        12 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 13 20
        78 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 17 8
        78 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 13 8
        12 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0851 :
    rowColumnCheck integerGrams directData pair0520 851 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0851
    851 pair_query0851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0851
      8 20 14 18 0
      0 0 0 0
      pair_query0520.permutations pair_query0851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0851
        520 851 66 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0851
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 18 20
        140 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 14 20
        206 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 18 8
        206 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 14 8
        140 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0904 :
    rowColumnCheck integerGrams directData pair0520 904 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0904
    904 pair_query0904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0904
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0904
      8 20 15 19 0
      0 0 0 0
      pair_query0520.permutations pair_query0904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0904
        520 904 66 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0904
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 19 20
        132 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 15 20
        198 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 19 8
        198 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 15 8
        132 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_1301 :
    rowColumnCheck integerGrams directData pair0520 1301 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1301
    1301 pair_query1301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1301
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1301
      8 20 23 36 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0520.permutations pair_query1301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1301
        520 1301 66 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1301
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 36 20
        102 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 23 20
        36 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 36 8
        36 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 23 8
        102 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0520_1466 :
    rowColumnCheck integerGrams directData pair0520 1466 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1466
    1466 pair_query1466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1466
      8 20 27 35 0
      0 0 0 0
      pair_query0520.permutations pair_query1466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1466
        520 1466 66 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1466
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 35 20
        98 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 27 20
        32 1 5 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 35 8
        32 1 34 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 27 8
        98 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_1504 :
    rowColumnCheck integerGrams directData pair0520 1504 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1504
    1504 pair_query1504.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1504
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1504
      8 20 28 34 0
      0 0 0 0
      pair_query0520.permutations pair_query1504.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1504
        520 1504 66 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1504
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 34 20
        34 1 5 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 28 20
        96 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 34 8
        96 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 28 8
        34 1 24 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
