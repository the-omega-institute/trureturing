/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch025
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch025.coefficient_0230_0590
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0230_0590 :
    rowColumnCheck integerGrams directData pair0230 590 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair0590
    590 pair_query0590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0590
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair0590
      3 35 9 32 0
      0 0 0 0
      pair_query0230.permutations pair_query0590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair0590
        230 590 228 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0590
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 32 35
        204 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 9 35
        40 2 9 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 32 3
        40 2 12 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2354 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 9 3
        204 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0230_0646 :
    rowColumnCheck integerGrams directData pair0230 646 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair0646
    646 pair_query0646.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0646
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair0646
      3 35 10 31 0
      0 0 0 0
      pair_query0230.permutations pair_query0646.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair0646
        230 646 228 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0646
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 31 35
        76 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 10 35
        168 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 31 3
        168 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 10 3
        76 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0230_0701 :
    rowColumnCheck integerGrams directData pair0230 701 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair0701
    701 pair_query0701.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0701
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair0701
      3 35 11 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0230.permutations pair_query0701.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair0701
        230 701 228 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0701
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 30 35
        68 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 11 35
        160 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 30 3
        160 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2356 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 11 3
        68 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2375 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0230_0919 :
    rowColumnCheck integerGrams directData pair0230 919 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair0919
    919 pair_query0919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair0919
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair0919
      3 35 15 34 0
      0 0 0 0
      pair_query0230.permutations pair_query0919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair0919
        230 919 228 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query0919
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 34 35
        64 1 3 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 15 35
        164 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 34 3
        164 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 15 3
        64 1 26 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1053 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0230_1111 :
    rowColumnCheck integerGrams directData pair0230 1111 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair1111
    1111 pair_query1111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair1111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair1111
      3 35 19 28 0
      0 0 0 0
      pair_query0230.permutations pair_query1111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair1111
        230 1111 228 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query1111
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 28 35
        2 1 3 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 19 35
        230 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query1308
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 19 28 3
        230 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2364 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 19 3
        2 1 35 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0230_1202 :
    rowColumnCheck integerGrams directData pair0230 1202 = true := by
  apply row_decoded_column integerGrams directData pair0230 pair1202
    1202 pair_query1202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair1202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0230 pair1202
      3 35 21 26 0
      0 0 0 0
      pair_query0230.permutations pair_query1202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0230 pair1202
        230 1202 228 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0230 pair_query1202
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 26 35
        198 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 21 35
        34 1 3 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 26 3
        34 1 35 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 21 3
        198 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_0231 :
    rowColumnCheck integerGrams directData pair0231 231 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0231
    231 pair_query0231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0231
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0231
      3 36 3 36 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0231.permutations pair_query0231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0231
        231 231 224 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0231
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 36 36
        0 0 3 36 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 3 36
        224 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 36 3
        224 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2415 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 3 3
        0 0 36 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2448 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2415 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0231_0476 :
    rowColumnCheck integerGrams directData pair0231 476 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0476
    476 pair_query0476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0476
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0476
      3 36 7 35 0
      0 0 0 0
      pair_query0231.permutations pair_query0476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0476
        231 476 224 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0476
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 35 36
        4 1 3 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 7 36
        228 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 35 3
        228 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2419 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 7 3
        4 1 36 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_0705 :
    rowColumnCheck integerGrams directData pair0231 705 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0705
    705 pair_query0705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0705
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0705
      3 36 11 34 0
      0 0 0 0
      pair_query0231.permutations pair_query0705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0705
        231 705 224 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0705
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 34 36
        68 1 3 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 11 36
        164 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 34 3
        164 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2423 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 11 3
        68 1 36 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_0759 :
    rowColumnCheck integerGrams directData pair0231 759 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0759
    759 pair_query0759.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0759
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0759
      3 36 12 33 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0231.permutations pair_query0759.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0759
        231 759 224 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0759
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 33 36
        192 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 12 36
        32 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 33 3
        32 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2424 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 12 3
        192 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0231_0812 :
    rowColumnCheck integerGrams directData pair0231 812 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0812
    812 pair_query0812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0812
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0812
      3 36 13 32 0
      0 0 0 0
      pair_query0231.permutations pair_query0812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0812
        231 812 224 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0812
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 32 36
        200 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 13 36
        40 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 32 3
        40 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2425 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 13 3
        200 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2444 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_0864 :
    rowColumnCheck integerGrams directData pair0231 864 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0864
    864 pair_query0864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0864
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0864
      3 36 14 31 0
      0 0 0 0
      pair_query0231.permutations pair_query0864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0864
        231 864 224 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0864
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 31 36
        72 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 14 36
        168 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 31 3
        168 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 14 3
        72 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2443 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_0915 :
    rowColumnCheck integerGrams directData pair0231 915 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair0915
    915 pair_query0915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0915
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair0915
      3 36 15 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0231.permutations pair_query0915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair0915
        231 915 224 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0915
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 30 36
        64 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 15 36
        160 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 30 3
        160 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 15 3
        64 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2442 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0231_1112 :
    rowColumnCheck integerGrams directData pair0231 1112 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair1112
    1112 pair_query1112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair1112
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair1112
      3 36 19 29 0
      0 0 0 0
      pair_query0231.permutations pair_query1112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair1112
        231 1112 224 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query1112
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 29 36
        2 1 3 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 29 19 36
        226 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0230 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 29 3
        226 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query1946
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 19 3
        2 1 36 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0231_1247 :
    rowColumnCheck integerGrams directData pair0231 1247 = true := by
  apply row_decoded_column integerGrams directData pair0231 pair1247
    1247 pair_query1247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair1247
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0231 pair1247
      3 36 22 26 0
      0 0 0 0
      pair_query0231.permutations pair_query1247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0231 pair1247
        231 1247 224 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0231 pair_query1247
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 26 36
        194 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 22 36
        34 1 3 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 26 3
        34 1 36 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 22 3
        194 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2438 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0232_0040 :
    rowColumnCheck integerGrams directData pair0232 40 = true := by
  apply row_decoded_column integerGrams directData pair0232 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0040
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0232 pair0040
      3 37 0 40 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0232.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0232 pair0040
        232 40 129 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 40 37
        128 1 10 17 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 0 37
        1 1 3 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0241 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 40 3
        1 1 10 13 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 0 3
        128 1 7 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2519 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0280 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0232_0105 :
    rowColumnCheck integerGrams directData pair0232 105 = true := by
  apply row_decoded_column integerGrams directData pair0232 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0232 pair0105
      3 37 1 39 0
      0 0 0 0
      pair_query0232.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0232 pair0105
        232 105 129 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 39 37
        136 1 30 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 1 37
        9 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 39 3
        9 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 1 3
        136 1 7 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0300 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0232_0169 :
    rowColumnCheck integerGrams directData pair0232 169 = true := by
  apply row_decoded_column integerGrams directData pair0232 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0232 pair0169
      3 37 2 38 0
      0 0 0 0
      pair_query0232.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0232 pair0169
        232 169 129 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 38 37
        8 1 30 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 2 37
        137 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 38 3
        137 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 2 3
        8 1 7 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0300 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0232_0232 :
    rowColumnCheck integerGrams directData pair0232 232 = true := by
  apply row_decoded_column integerGrams directData pair0232 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0232
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0232 pair0232
      3 37 3 37 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0232.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0232 pair0232
        232 232 129 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 37 37
        0 0 3 37 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 3 37
        129 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 37 3
        129 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 3 3
        0 0 37 3 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2482 (by decide +kernel))
  · exact scalar030_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
