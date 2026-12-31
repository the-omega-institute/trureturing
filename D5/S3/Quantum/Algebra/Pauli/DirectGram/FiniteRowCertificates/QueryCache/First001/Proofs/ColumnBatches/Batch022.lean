/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch022
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch022.coefficient_0093_0343
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0093_0343 :
    rowColumnCheck integerGrams directData pair0093 343 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0343
    343 pair_query0343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0343
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0343
      1 27 5 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0093.permutations pair_query0343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0343
        93 343 46 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0343
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 5 23 27
        4 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0072 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 5 27
        42 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0090 ordered_query0362
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 5 23 1
        42 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1814 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 5 1
        4 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0336
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0093_0407 :
    rowColumnCheck integerGrams directData pair0093 407 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0407
    407 pair_query0407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0407
      1 27 6 26 0
      0 0 0 0
      pair_query0093.permutations pair_query0407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0407
        93 407 46 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0407
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 6 26 27
        132 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0073 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 26 6 27
        170 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0093 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 26 1
        170 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1815 ordered_query1743
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 6 1
        132 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0403
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_0466 :
    rowColumnCheck integerGrams directData pair0093 466 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0466
    466 pair_query0466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0466
      1 27 7 25 0
      0 0 0 0
      pair_query0093.permutations pair_query0466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0466
        93 466 46 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0466
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 7 25 27
        140 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0074 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 25 7 27
        162 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0092 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 25 1
        162 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1816 ordered_query1676
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 7 1
        140 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0470
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_0587 :
    rowColumnCheck integerGrams directData pair0093 587 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0587
    587 pair_query0587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0587
      1 27 9 29 0
      0 0 0 0
      pair_query0093.permutations pair_query0587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0587
        93 587 46 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0587
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 9 29 27
        68 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0076 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 9 27
        106 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 29 1
        106 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 9 1
        68 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0604
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_0808 :
    rowColumnCheck integerGrams directData pair0093 808 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair0808
    808 pair_query0808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair0808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair0808
      1 27 13 28 0
      0 0 0 0
      pair_query0093.permutations pair_query0808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair0808
        93 808 46 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query0808
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 13 28 27
        64 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0080 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 13 27
        110 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 28 1
        110 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 13 1
        64 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0872
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_1020 :
    rowColumnCheck integerGrams directData pair0093 1020 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair1020
    1020 pair_query1020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair1020
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair1020
      1 27 17 34 0
      0 0 0 0
      pair_query0093.permutations pair_query1020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair1020
        93 1020 46 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query1020
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 34 27
        2 1 1 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 34 17 27
        44 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0101 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 34 1
        44 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1826 ordered_query2279
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 17 1
        2 1 24 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0971 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0093_1161 :
    rowColumnCheck integerGrams directData pair0093 1161 = true := by
  apply row_decoded_column integerGrams directData pair0093 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0093 pair1161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0093 pair1161
      1 27 20 31 0
      0 0 0 0
      pair_query0093.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0093 pair1161
        93 1161 46 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0093 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 20 31 27
        14 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0087 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 20 27
        32 1 1 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 31 1
        32 1 24 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0971 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 20 1
        14 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query1341
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_0094 :
    rowColumnCheck integerGrams directData pair0094 94 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0094
    94 pair_query0094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0094
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0094
      1 28 1 28 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0094.permutations pair_query0094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0094
        94 94 110 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0094
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 28 28
        0 0 1 28 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 1 28
        110 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query0095
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 1 28 1
        110 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1877 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 1 1
        0 0 28 1 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1877 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0094_0349 :
    rowColumnCheck integerGrams directData pair0094 349 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0349
    349 pair_query0349.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0349
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0349
      1 28 5 29 0
      0 0 0 0
      pair_query0094.permutations pair_query0349.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0349
        94 349 110 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0349
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 5 29 28
        4 1 1 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0072 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 5 28
        106 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query0363
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 5 29 1
        106 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1881 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 5 1
        4 1 25 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0336
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_0524 :
    rowColumnCheck integerGrams directData pair0094 524 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0524
    524 pair_query0524.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0524
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0524
      1 28 8 24 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0094.permutations pair_query0524.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0524
        94 524 110 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0524
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 8 24 28
        76 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0075 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 8 28
        34 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 24 1
        34 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1884 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 8 1
        76 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0537
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0094_0581 :
    rowColumnCheck integerGrams directData pair0094 581 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0581
    581 pair_query0581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0581
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0581
      1 28 9 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0094.permutations pair_query0581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0581
        94 581 110 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0581
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 9 23 28
        68 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0076 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 9 28
        42 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0090 ordered_query0631
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 9 23 1
        42 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1885 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 9 1
        68 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0604
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0094_0641 :
    rowColumnCheck integerGrams directData pair0094 641 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0641
    641 pair_query0641.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0641
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0641
      1 28 10 26 0
      0 0 0 0
      pair_query0094.permutations pair_query0641.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0641
        94 641 110 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0641
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 10 26 28
        196 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0077 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 26 10 28
        170 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0093 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 26 1
        170 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1886 ordered_query1743
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 10 1
        196 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0671
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_0696 :
    rowColumnCheck integerGrams directData pair0094 696 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0696
    696 pair_query0696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0696
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0696
      1 28 11 25 0
      0 0 0 0
      pair_query0094.permutations pair_query0696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0696
        94 696 110 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0696
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 11 25 28
        204 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0078 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 25 11 28
        162 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0092 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 25 1
        162 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1887 ordered_query1676
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 11 1
        204 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0738
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_0807 :
    rowColumnCheck integerGrams directData pair0094 807 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair0807
    807 pair_query0807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair0807
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair0807
      1 28 13 27 0
      0 0 0 0
      pair_query0094.permutations pair_query0807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair0807
        94 807 110 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query0807
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 13 27 28
        64 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0080 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 13 28
        46 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query0899
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 13 27 1
        46 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1889 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 13 1
        64 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0872
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_1021 :
    rowColumnCheck integerGrams directData pair0094 1021 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair1021
    1021 pair_query1021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair1021
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair1021
      1 28 17 35 0
      0 0 0 0
      pair_query0094.permutations pair_query1021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair1021
        94 1021 110 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query1021
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 35 28
        2 1 1 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0084 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 35 17 28
        108 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0102 ordered_query1167
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 17 35 1
        108 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1893 ordered_query2346
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 17 1
        2 1 25 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0094_1207 :
    rowColumnCheck integerGrams directData pair0094 1207 = true := by
  apply row_decoded_column integerGrams directData pair0094 pair1207
    1207 pair_query1207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0094 pair1207
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0094 pair1207
      1 28 21 31 0
      0 0 0 0
      pair_query0094.permutations pair_query1207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0094 pair1207
        94 1207 110 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0094 pair_query1207
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 21 31 28
        78 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0088 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 31 21 28
        32 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0098 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 31 1
        32 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query2078
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 21 1
        78 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1907 ordered_query1408
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0095_0095 :
    rowColumnCheck integerGrams directData pair0095 95 = true := by
  apply row_decoded_column integerGrams directData pair0095 pair0095
    95 pair_query0095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0095 pair0095
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0095 pair0095
      1 29 1 29 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0095.permutations pair_query0095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0095 pair0095
        95 95 106 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0095 pair_query0095
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 29 29
        0 0 1 29 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 29 1 29
        106 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0096 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 29 1
        106 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1944 ordered_query1944
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 1 1
        0 0 29 1 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1944 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0095_0348 :
    rowColumnCheck integerGrams directData pair0095 348 = true := by
  apply row_decoded_column integerGrams directData pair0095 pair0348
    348 pair_query0348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0095 pair0348
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0095 pair0348
      1 29 5 28 0
      0 0 0 0
      pair_query0095.permutations pair_query0348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0095 pair0348
        95 348 106 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0095 pair_query0348
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 5 28 29
        4 1 1 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0072 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 28 5 29
        110 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0095 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 28 1
        110 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1948 ordered_query1877
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 5 1
        4 1 35 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0336
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0095_0585 :
    rowColumnCheck integerGrams directData pair0095 585 = true := by
  apply row_decoded_column integerGrams directData pair0095 pair0585
    585 pair_query0585.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0095 pair0585
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0095 pair0585
      1 29 9 27 0
      0 0 0 0
      pair_query0095.permutations pair_query0585.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0095 pair0585
        95 585 106 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0095 pair_query0585
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 9 27 29
        68 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0076 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 27 9 29
        46 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0094 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 27 1
        46 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query1810
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 9 1
        68 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0604
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0095_0750 :
    rowColumnCheck integerGrams directData pair0095 750 = true := by
  apply row_decoded_column integerGrams directData pair0095 pair0750
    750 pair_query0750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0095 pair0750
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0095 pair0750
      1 29 12 24 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0095.permutations pair_query0750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0095 pair0750
        95 750 106 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0095 pair_query0750
        holo_map106 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 12 24 29
        72 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0079 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 24 12 29
        34 1 1 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0091 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 24 1
        34 1 16 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1609
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 12 1
        72 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0805
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
