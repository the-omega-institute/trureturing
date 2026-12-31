/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch016.coefficient_1829_0838
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1829_0838 :
    rowColumnCheck integerGrams directData pair1829 838 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair0838
    838 pair_query0838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair0838
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair0838
      37 53 13 58 0
      0 0 0 0
      pair_query1829.permutations pair_query0838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair0838
        1829 838 80 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query0838
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 58 53
        73 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query3939
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 13 53
        25 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 58 37
        25 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 58 13 37
        73 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3609 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_0892 :
    rowColumnCheck integerGrams directData pair1829 892 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair0892
    892 pair_query0892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair0892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair0892
      37 53 14 59 0
      0 0 0 0
      pair_query1829.permutations pair_query0892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair0892
        1829 892 80 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query0892
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 59 53
        201 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 14 53
        153 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 59 37
        153 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 14 37
        201 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3610 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_0945 :
    rowColumnCheck integerGrams directData pair1829 945 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair0945
    945 pair_query0945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair0945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair0945
      37 53 15 60 0
      0 0 0 0
      pair_query1829.permutations pair_query0945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair0945
        1829 945 80 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query0945
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 60 53
        193 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query4073
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 15 53
        145 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 60 37
        145 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 60 15 37
        193 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3611 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1285 :
    rowColumnCheck integerGrams directData pair1829 1285 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1285
    1285 pair_query1285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1285
      37 53 22 64 0
      0 0 0 0
      pair_query1829.permutations pair_query1285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1285
        1829 1285 80 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1285
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 64 53
        67 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query4341
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 22 53
        19 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 64 37
        19 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 64 22 37
        67 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3615 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1573 :
    rowColumnCheck integerGrams directData pair1829 1573 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1573
    1573 pair_query1573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1573
      37 53 29 65 0
      0 0 0 0
      pair_query1829.permutations pair_query1573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1573
        1829 1573 80 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1573
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 65 53
        99 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query4408
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 29 53
        51 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 65 37
        51 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 65 29 37
        99 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3616 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1812 :
    rowColumnCheck integerGrams directData pair1829 1812 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1812
    1812 pair_query1812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1812
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1812
      37 53 36 66 0
      0 0 0 0
      pair_query1829.permutations pair_query1812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1812
        1829 1812 80 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1812
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 66 53
        97 3 7 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query4475
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 36 53
        49 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 66 37
        49 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3587 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 66 36 37
        97 3 14 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3617 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1829 :
    rowColumnCheck integerGrams directData pair1829 1829 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1829
    1829 pair_query1829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1829
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1829
      37 53 37 53 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1829.permutations pair_query1829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1829
        1829 1829 80 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1829
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 53 53
        0 0 37 53 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 37 53
        80 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 53 37
        80 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 37 37
        0 0 53 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3588 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1829_1938 :
    rowColumnCheck integerGrams directData pair1829 1938 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1938
      37 53 41 52 0
      0 0 0 0
      pair_query1829.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1938
        1829 1938 80 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 52 53
        4 1 7 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 41 53
        84 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 52 37
        84 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 41 37
        4 1 38 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1962 :
    rowColumnCheck integerGrams directData pair1829 1962 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1962
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1962
      37 53 42 51 0
      0 0 0 0
      pair_query1829.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1962
        1829 1962 80 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 51 53
        68 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 42 53
        20 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 51 37
        20 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3593 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 42 37
        68 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1982 :
    rowColumnCheck integerGrams directData pair1829 1982 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1982
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1982
      37 53 43 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1829.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1982
        1829 1982 80 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 47 53
        64 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 43 53
        16 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 47 37
        16 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3594 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 43 37
        64 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1830_0064 :
    rowColumnCheck integerGrams directData pair1830 64 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair0064
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair0064
      37 54 0 64 0
      0 0 0 0
      pair_query1830.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair0064
        1830 64 18 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 64 54
        1 1 10 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 0 54
        19 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 64 37
        19 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 0 37
        1 1 27 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_0993 :
    rowColumnCheck integerGrams directData pair1830 993 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair0993
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair0993
      37 54 16 57 0
      0 0 0 0
      pair_query1830.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair0993
        1830 993 18 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 57 54
        3 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 16 54
        17 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 57 37
        17 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 16 37
        3 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1044 :
    rowColumnCheck integerGrams directData pair1830 1044 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1044
      37 54 17 58 0
      0 0 0 0
      pair_query1830.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1044
        1830 1044 18 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 58 54
        11 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 17 54
        25 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 58 37
        25 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 17 37
        11 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1094 :
    rowColumnCheck integerGrams directData pair1830 1094 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1094
      37 54 18 59 0
      0 0 0 0
      pair_query1830.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1094
        1830 1094 18 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 59 54
        139 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 18 54
        153 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 59 37
        153 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 18 37
        139 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1143 :
    rowColumnCheck integerGrams directData pair1830 1143 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1143
      37 54 19 60 0
      0 0 0 0
      pair_query1830.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1143
        1830 1143 18 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 60 54
        131 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 19 54
        145 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 60 37
        145 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 19 37
        131 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1191 :
    rowColumnCheck integerGrams directData pair1830 1191 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1191
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1191
      37 54 20 61 0
      0 0 0 0
      pair_query1830.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1191
        1830 1191 18 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 61 54
        7 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 20 54
        21 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 61 37
        21 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 20 37
        7 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1238 :
    rowColumnCheck integerGrams directData pair1830 1238 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1238
      37 54 21 62 0
      0 0 0 0
      pair_query1830.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1238
        1830 1238 18 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 62 54
        71 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 21 54
        85 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 62 37
        85 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 21 37
        71 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1284 :
    rowColumnCheck integerGrams directData pair1830 1284 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1284
      37 54 22 63 0
      0 0 0 0
      pair_query1830.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1284
        1830 1284 18 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 63 54
        67 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 22 54
        81 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 63 37
        81 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 22 37
        67 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1331 :
    rowColumnCheck integerGrams directData pair1830 1331 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1331
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1331
      37 54 23 66 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1830.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1331
        1830 1331 18 2 11 8 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 66 54
        35 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 23 54
        49 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 66 37
        49 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 23 37
        35 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
