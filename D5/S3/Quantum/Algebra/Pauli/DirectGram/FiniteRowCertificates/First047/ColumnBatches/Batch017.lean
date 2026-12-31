/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch017.coefficient_2086_1302
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2086_1302 :
    rowColumnCheck integerGrams directData pair2086 1302 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1302
      47 65 23 37 0
      0 0 0 0
      pair_query2086.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1302
        2086 1302 35 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 37 65
        51 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 23 65
        16 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 37 47
        16 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 23 47
        51 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1346 :
    rowColumnCheck integerGrams directData pair2086 1346 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1346
      47 65 24 38 0
      0 0 0 0
      pair_query2086.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1346
        2086 1346 35 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 38 65
        59 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 24 65
        24 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 38 47
        24 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 24 47
        59 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4393 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1389 :
    rowColumnCheck integerGrams directData pair2086 1389 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1389
      47 65 25 39 0
      0 0 0 0
      pair_query2086.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1389
        2086 1389 35 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 39 65
        187 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 25 65
        152 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 39 47
        152 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 25 47
        187 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1431 :
    rowColumnCheck integerGrams directData pair2086 1431 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1431
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1431
      47 65 26 40 0
      0 0 0 0
      pair_query2086.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1431
        2086 1431 35 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 40 65
        179 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 26 65
        144 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 40 47
        144 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 26 47
        179 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1472 :
    rowColumnCheck integerGrams directData pair2086 1472 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1472
      47 65 27 41 0
      0 0 0 0
      pair_query2086.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1472
        2086 1472 35 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 41 65
        55 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 27 65
        20 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 41 47
        20 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 27 47
        55 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1512 :
    rowColumnCheck integerGrams directData pair2086 1512 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1512
      47 65 28 42 0
      0 0 0 0
      pair_query2086.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1512
        2086 1512 35 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 42 65
        119 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 28 65
        84 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 42 47
        84 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 28 47
        119 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4397 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1551 :
    rowColumnCheck integerGrams directData pair2086 1551 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1551
    1551 pair_query1551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1551
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1551
      47 65 29 43 0
      0 0 0 0
      pair_query2086.permutations pair_query1551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1551
        2086 1551 35 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1551
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 43 65
        115 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 29 65
        80 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 43 47
        80 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 29 47
        115 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_1589 :
    rowColumnCheck integerGrams directData pair2086 1589 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair1589
    1589 pair_query1589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair1589
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair1589
      47 65 30 44 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2086.permutations pair_query1589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair1589
        2086 1589 35 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query1589
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 44 65
        49 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 30 65
        18 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 44 47
        18 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 30 47
        49 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2086_2086 :
    rowColumnCheck integerGrams directData pair2086 2086 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair2086
    2086 pair_query2086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2086
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair2086
      47 65 47 65 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query2086.permutations pair_query2086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair2086
        2086 2086 35 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2086
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 65 65
        0 0 47 65 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 47 65
        35 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 65 47
        35 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 47 47
        0 0 65 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4402 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_2086_2199 :
    rowColumnCheck integerGrams directData pair2086 2199 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair2199
    2199 pair_query2199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair2199
      47 65 54 66 0
      0 0 0 0
      pair_query2086.permutations pair_query2199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair2199
        2086 2199 35 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2199
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 66 65
        2 1 8 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 54 65
        33 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 66 47
        33 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 54 47
        2 1 29 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2086_2202 :
    rowColumnCheck integerGrams directData pair2086 2202 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair2202
    2202 pair_query2202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2202
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair2202
      47 65 55 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query2086.permutations pair_query2202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair2202
        2086 2202 35 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2202
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 57 65
        34 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 55 65
        1 1 20 28 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 57 47
        1 1 38 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 55 47
        34 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_2086_2220 :
    rowColumnCheck integerGrams directData pair2086 2220 = true := by
  apply row_decoded_column integerGrams directData pair2086 pair2220
    2220 pair_query2220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2086 pair2220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2086 pair2220
      47 65 56 64 0
      0 0 0 0
      pair_query2086.permutations pair_query2220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2086 pair2220
        2086 2220 35 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2086 pair_query2220
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 64 65
        32 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 56 65
        3 2 20 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 64 47
        3 2 26 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 56 47
        32 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_0046 :
    rowColumnCheck integerGrams directData pair2087 46 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair0046
    46 pair_query0046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair0046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair0046
      47 66 0 46 0
      0 0 0 0
      pair_query2087.permutations pair_query0046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair0046
        2087 46 33 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query0046
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 46 66
        17 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 0 66
        48 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 46 47
        48 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4422 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 0 47
        17 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_0981 :
    rowColumnCheck integerGrams directData pair2087 981 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair0981
    981 pair_query0981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair0981
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair0981
      47 66 16 45 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2087.permutations pair_query0981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair0981
        2087 981 33 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query0981
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 45 66
        19 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 16 66
        50 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 45 47
        50 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 16 47
        19 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2087_1309 :
    rowColumnCheck integerGrams directData pair2087 1309 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1309
    1309 pair_query1309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1309
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1309
      47 66 23 44 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2087.permutations pair_query1309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1309
        2087 1309 33 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1309
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 44 66
        51 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 23 66
        18 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 44 47
        18 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4445 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 23 47
        51 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4466 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2087_1582 :
    rowColumnCheck integerGrams directData pair2087 1582 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1582
    1582 pair_query1582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1582
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1582
      47 66 30 37 0
      0 0 0 0
      pair_query2087.permutations pair_query1582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1582
        2087 1582 33 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1582
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 37 66
        49 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 30 66
        16 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 37 47
        16 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 30 47
        49 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_1619 :
    rowColumnCheck integerGrams directData pair2087 1619 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1619
    1619 pair_query1619.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1619
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1619
      47 66 31 38 0
      0 0 0 0
      pair_query2087.permutations pair_query1619.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1619
        2087 1619 33 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1619
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 38 66
        57 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query2612
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 31 66
        24 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 38 47
        24 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 38 31 47
        57 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4460 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_1655 :
    rowColumnCheck integerGrams directData pair2087 1655 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1655
    1655 pair_query1655.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1655
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1655
      47 66 32 39 0
      0 0 0 0
      pair_query2087.permutations pair_query1655.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1655
        2087 1655 33 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1655
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 39 66
        185 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 32 66
        152 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 39 47
        152 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 32 47
        185 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_1690 :
    rowColumnCheck integerGrams directData pair2087 1690 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1690
    1690 pair_query1690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1690
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1690
      47 66 33 40 0
      0 0 0 0
      pair_query2087.permutations pair_query1690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1690
        2087 1690 33 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1690
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 40 66
        177 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 33 66
        144 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 40 47
        144 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 33 47
        177 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2087_1724 :
    rowColumnCheck integerGrams directData pair2087 1724 = true := by
  apply row_decoded_column integerGrams directData pair2087 pair1724
    1724 pair_query1724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2087 pair1724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2087 pair1724
      47 66 34 41 0
      0 0 0 0
      pair_query2087.permutations pair_query1724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2087 pair1724
        2087 1724 33 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2087 pair_query1724
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 41 66
        53 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 34 66
        20 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 41 47
        20 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 34 47
        53 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4463 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
