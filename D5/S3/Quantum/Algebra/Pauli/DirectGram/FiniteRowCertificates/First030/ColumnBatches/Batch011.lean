/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch011.coefficient_1587_1787
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1587_1787 :
    rowColumnCheck integerGrams directData pair1587 1787 = true := by
  apply row_decoded_column integerGrams directData pair1587 pair1787
    1787 pair_query1787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1587 pair1787
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1587 pair1787
      30 42 36 41 0
      0 0 0 0
      pair_query1587.permutations pair_query1787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1587 pair1787
        1587 1787 101 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1587 pair_query1787
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 41 42
        64 1 6 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 36 42
        37 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 41 30
        37 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 36 30
        64 1 27 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1096 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1587_2172 :
    rowColumnCheck integerGrams directData pair1587 2172 = true := by
  apply row_decoded_column integerGrams directData pair1587 pair2172
    2172 pair_query2172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1587 pair2172
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1587 pair2172
      30 42 52 66 0
      0 0 0 0
      pair_query1587.permutations pair_query2172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1587 pair2172
        1587 2172 101 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1587 pair_query2172
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 66 42
        117 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 52 42
        16 1 9 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 66 30
        16 1 35 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 52 30
        117 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2880 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1587_2218 :
    rowColumnCheck integerGrams directData pair1587 2218 = true := by
  apply row_decoded_column integerGrams directData pair1587 pair2218
    2218 pair_query2218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1587 pair2218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1587 pair2218
      30 42 56 62 0
      0 0 0 0
      pair_query1587.permutations pair_query2218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1587 pair2218
        1587 2218 101 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1587 pair_query2218
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 62 42
        17 1 9 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 56 42
        116 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2072 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 62 30
        116 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 56 30
        17 1 25 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1019 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_0772 :
    rowColumnCheck integerGrams directData pair1588 772 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair0772
    772 pair_query0772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair0772
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair0772
      30 43 12 46 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1588.permutations pair_query0772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair0772
        1588 772 97 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query0772
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 46 43
        96 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 12 43
        1 1 9 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 46 30
        1 1 16 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2893 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 12 30
        96 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1588_1266 :
    rowColumnCheck integerGrams directData pair1588 1266 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1266
    1266 pair_query1266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1266
      30 43 22 45 0
      0 0 0 0
      pair_query1588.permutations pair_query1266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1266
        1588 1266 97 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1266
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 45 43
        98 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 22 43
        3 2 9 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 45 30
        3 2 16 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2903 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 22 30
        98 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_1552 :
    rowColumnCheck integerGrams directData pair1588 1552 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1552
    1552 pair_query1552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1552
      30 43 29 44 0
      0 0 0 0
      pair_query1588.permutations pair_query1552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1552
        1588 1552 97 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1552
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 44 43
        66 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 44 29 43
        35 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2054 ordered_query1986
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 29 44 30
        35 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2910 ordered_query2978
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 29 30
        66 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_1588 :
    rowColumnCheck integerGrams directData pair1588 1588 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1588
    1588 pair_query1588.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1588
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1588
      30 43 30 43 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1588.permutations pair_query1588.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1588
        1588 1588 97 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1588
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 43 43
        0 0 30 43 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 43 30 43
        97 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2053 ordered_query2053
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 30 43 30
        97 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2911 ordered_query2911
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 30 30
        0 0 43 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2911 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1588_1725 :
    rowColumnCheck integerGrams directData pair1588 1725 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1725
    1725 pair_query1725.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1725
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1725
      30 43 34 42 0
      0 0 0 0
      pair_query1588.permutations pair_query1725.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1725
        1588 1725 97 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1725
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 42 43
        4 1 6 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 42 34 43
        101 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2052 ordered_query2321
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 34 42 30
        101 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2915 ordered_query2844
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 34 30
        4 1 37 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_1756 :
    rowColumnCheck integerGrams directData pair1588 1756 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1756
    1756 pair_query1756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1756
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1756
      30 43 35 41 0
      0 0 0 0
      pair_query1588.permutations pair_query1756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1756
        1588 1756 97 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1756
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 41 43
        68 1 6 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 35 43
        37 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 41 30
        37 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2916 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 35 30
        68 1 37 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1496 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_1783 :
    rowColumnCheck integerGrams directData pair1588 1783 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair1783
    1783 pair_query1783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair1783
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair1783
      30 43 36 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1588.permutations pair_query1783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair1783
        1588 1783 97 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query1783
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 37 43
        64 1 6 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 36 43
        33 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 37 30
        33 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2917 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 36 30
        64 1 17 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2918 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0696 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1588_2186 :
    rowColumnCheck integerGrams directData pair1588 2186 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair2186
    2186 pair_query2186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair2186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair2186
      30 43 53 66 0
      0 0 0 0
      pair_query1588.permutations pair_query2186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair2186
        1588 2186 97 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query2186
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 66 43
        113 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query4465
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 53 43
        16 1 9 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 66 30
        16 1 36 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 66 53 30
        113 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2947 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1588_2219 :
    rowColumnCheck integerGrams directData pair1588 2219 = true := by
  apply row_decoded_column integerGrams directData pair1588 pair2219
    2219 pair_query2219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1588 pair2219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1588 pair2219
      30 43 56 63 0
      0 0 0 0
      pair_query1588.permutations pair_query2219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1588 pair2219
        1588 2219 97 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1588 pair_query2219
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 63 43
        17 1 9 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 63 56 43
        112 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2073 ordered_query3795
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 56 63 30
        112 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2937 ordered_query4251
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 56 30
        17 1 26 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1059 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_0045 :
    rowColumnCheck integerGrams directData pair1589 45 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair0045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair0045
      30 44 0 45 0
      0 0 0 0
      pair_query1589.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair0045
        1589 45 35 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 45 44
        32 1 10 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 0 44
        3 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 45 30
        3 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2948 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 0 30
        32 1 37 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_0982 :
    rowColumnCheck integerGrams directData pair1589 982 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair0982
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair0982
      30 44 16 46 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query1589.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair0982
        1589 982 35 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 46 44
        34 1 30 37 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 16 44
        1 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 46 30
        1 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 16 30
        34 1 27 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1100 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_1589_1302 :
    rowColumnCheck integerGrams directData pair1589 1302 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1302
      30 44 23 37 0
      0 0 0 0
      pair_query1589.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1302
        1589 1302 35 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 37 44
        2 1 30 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 23 44
        33 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 37 30
        33 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 23 30
        2 1 17 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_1346 :
    rowColumnCheck integerGrams directData pair1589 1346 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1346
      30 44 24 38 0
      0 0 0 0
      pair_query1589.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1346
        1589 1346 35 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 38 44
        10 2 24 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 38 24 44
        41 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2048 ordered_query1652
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 24 38 30
        41 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2972 ordered_query2576
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 24 30
        10 2 14 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_1389 :
    rowColumnCheck integerGrams directData pair1589 1389 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1389
      30 44 25 39 0
      0 0 0 0
      pair_query1589.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1389
        1589 1389 35 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 39 44
        138 2 24 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 39 25 44
        169 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2049 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 39 30
        169 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query2643
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 25 30
        138 2 14 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_1431 :
    rowColumnCheck integerGrams directData pair1589 1431 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1431
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1431
      30 44 26 40 0
      0 0 0 0
      pair_query1589.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1431
        1589 1431 35 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 40 44
        130 2 24 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 26 44
        161 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 40 30
        161 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 26 30
        130 2 14 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_1472 :
    rowColumnCheck integerGrams directData pair1589 1472 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1472
      30 44 27 41 0
      0 0 0 0
      pair_query1589.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1472
        1589 1472 35 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 41 44
        6 2 24 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 27 44
        37 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 41 30
        37 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 27 30
        6 2 14 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1589_1512 :
    rowColumnCheck integerGrams directData pair1589 1512 = true := by
  apply row_decoded_column integerGrams directData pair1589 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1589 pair1512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1589 pair1512
      30 44 28 42 0
      0 0 0 0
      pair_query1589.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1589 pair1512
        1589 1512 35 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1589 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 42 44
        70 2 24 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 42 28 44
        101 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2052 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 42 30
        101 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query2844
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 28 30
        70 2 14 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2990 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
