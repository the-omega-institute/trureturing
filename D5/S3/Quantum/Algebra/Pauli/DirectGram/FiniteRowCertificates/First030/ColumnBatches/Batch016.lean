/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch016
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch016.coefficient_1595_1630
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1595_1630 :
    rowColumnCheck integerGrams directData pair1595 1630 = true := by
  apply row_decoded_column integerGrams directData pair1595 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1595 pair1630
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1595 pair1630
      30 50 31 49 0
      0 0 0 0
      pair_query1595.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1595 pair1630
        1595 1630 177 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1595 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 49 50
        8 1 6 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 31 50
        185 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2059 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 49 30
        185 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 31 30
        8 1 38 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1595_1664 :
    rowColumnCheck integerGrams directData pair1595 1664 = true := by
  apply row_decoded_column integerGrams directData pair1595 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1595 pair1664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1595 pair1664
      30 50 32 48 0
      0 0 0 0
      pair_query1595.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1595 pair1664
        1595 1664 177 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1595 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 48 50
        136 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 48 32 50
        57 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2058 ordered_query2194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 32 48 30
        57 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3382 ordered_query3246
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 32 30
        136 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1595_1697 :
    rowColumnCheck integerGrams directData pair1595 1697 = true := by
  apply row_decoded_column integerGrams directData pair1595 pair1697
    1697 pair_query1697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1595 pair1697
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1595 pair1697
      30 50 33 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1595.permutations pair_query1697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1595 pair1697
        1595 1697 177 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1595 pair_query1697
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 47 50
        128 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 33 50
        49 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 47 30
        49 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3383 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 33 30
        128 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1595_1926 :
    rowColumnCheck integerGrams directData pair1595 1926 = true := by
  apply row_decoded_column integerGrams directData pair1595 pair1926
    1926 pair_query1926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1595 pair1926
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1595 pair1926
      30 50 40 66 0
      0 0 0 0
      pair_query1595.permutations pair_query1926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1595 pair1926
        1595 1926 177 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1595 pair_query1926
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 66 50
        161 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 40 50
        16 1 9 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 66 30
        16 1 23 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 40 30
        161 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1595_2061 :
    rowColumnCheck integerGrams directData pair1595 2061 = true := by
  apply row_decoded_column integerGrams directData pair1595 pair2061
    2061 pair_query2061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1595 pair2061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1595 pair2061
      30 50 46 60 0
      0 0 0 0
      pair_query1595.permutations pair_query2061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1595 pair2061
        1595 2061 177 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1595 pair_query2061
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 60 50
        1 1 9 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 60 46 50
        176 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2070 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 60 30
        176 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query4050
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 46 30
        1 1 23 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0939 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_0314 :
    rowColumnCheck integerGrams directData pair1596 314 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair0314
    314 pair_query0314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair0314
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair0314
      30 51 4 56 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1596.permutations pair_query0314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair0314
        1596 314 53 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query0314
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 56 51
        36 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 4 51
        17 1 9 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 56 30
        17 1 14 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 4 30
        36 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1596_1185 :
    rowColumnCheck integerGrams directData pair1596 1185 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1185
    1185 pair_query1185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1185
      30 51 20 55 0
      0 0 0 0
      pair_query1596.permutations pair_query1185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1185
        1596 1185 53 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1185
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 55 51
        38 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 20 51
        19 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2065 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 55 30
        19 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 20 30
        38 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_1485 :
    rowColumnCheck integerGrams directData pair1596 1485 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1485
    1485 pair_query1485.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1485
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1485
      30 51 27 54 0
      0 0 0 0
      pair_query1596.permutations pair_query1485.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1485
        1596 1485 53 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1485
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 54 51
        6 2 24 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 27 51
        51 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 54 30
        51 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 27 30
        6 2 6 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_1596 :
    rowColumnCheck integerGrams directData pair1596 1596 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1596
    1596 pair_query1596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1596
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1596
      30 51 30 51 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1596.permutations pair_query1596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1596
        1596 1596 53 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1596
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 51 51
        0 0 30 51 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 30 51
        53 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 51 30
        53 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 30 30
        0 0 51 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3447 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1596_1730 :
    rowColumnCheck integerGrams directData pair1596 1730 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1730
    1730 pair_query1730.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1730
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1730
      30 51 34 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1596.permutations pair_query1730.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1730
        1596 1730 53 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1730
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 47 51
        4 1 6 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 34 51
        49 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 47 30
        49 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3451 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 34 30
        4 1 18 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0736 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1596_1768 :
    rowColumnCheck integerGrams directData pair1596 1768 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1768
    1768 pair_query1768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1768
      30 51 35 53 0
      0 0 0 0
      pair_query1596.permutations pair_query1768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1768
        1596 1768 53 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1768
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 53 51
        68 1 6 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 35 51
        113 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 53 30
        113 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3452 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 35 30
        68 1 28 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_1798 :
    rowColumnCheck integerGrams directData pair1596 1798 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1798
    1798 pair_query1798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1798
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1798
      30 51 36 52 0
      0 0 0 0
      pair_query1596.permutations pair_query1798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1798
        1596 1798 53 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1798
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 52 51
        64 1 6 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 36 51
        117 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query2463
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 36 52 30
        117 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3453 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 36 30
        64 1 38 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1536 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_1952 :
    rowColumnCheck integerGrams directData pair1596 1952 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair1952
    1952 pair_query1952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair1952
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair1952
      30 51 41 66 0
      0 0 0 0
      pair_query1596.permutations pair_query1952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair1952
        1596 1952 53 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query1952
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 66 51
        37 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 41 51
        16 1 9 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 66 30
        16 1 24 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0979 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 41 30
        37 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3483 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1596_2062 :
    rowColumnCheck integerGrams directData pair1596 2062 = true := by
  apply row_decoded_column integerGrams directData pair1596 pair2062
    2062 pair_query2062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1596 pair2062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1596 pair2062
      30 51 46 61 0
      0 0 0 0
      pair_query1596.permutations pair_query2062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1596 pair2062
        1596 2062 53 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1596 pair_query2062
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 61 51
        1 1 9 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 61 46 51
        52 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2071 ordered_query3133
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 46 61 30
        52 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3463 ordered_query4117
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 46 30
        1 1 24 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0979 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1597_0556 :
    rowColumnCheck integerGrams directData pair1597 556 = true := by
  apply row_decoded_column integerGrams directData pair1597 pair0556
    556 pair_query0556.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1597 pair0556
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1597 pair0556
      30 52 8 56 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1597.permutations pair_query0556.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1597 pair0556
        1597 556 117 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1597 pair_query0556
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 56 52
        100 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 8 52
        17 1 9 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 56 30
        17 1 15 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 8 30
        100 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1597_1231 :
    rowColumnCheck integerGrams directData pair1597 1231 = true := by
  apply row_decoded_column integerGrams directData pair1597 pair1231
    1231 pair_query1231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1597 pair1231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1597 pair1231
      30 52 21 55 0
      0 0 0 0
      pair_query1597.permutations pair_query1231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1597 pair1231
        1597 1231 117 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1597 pair_query1231
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 55 52
        102 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 21 52
        19 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2065 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 55 30
        19 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 21 30
        102 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1597_1524 :
    rowColumnCheck integerGrams directData pair1597 1524 = true := by
  apply row_decoded_column integerGrams directData pair1597 pair1524
    1524 pair_query1524.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1597 pair1524
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1597 pair1524
      30 52 28 54 0
      0 0 0 0
      pair_query1597.permutations pair_query1524.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1597 pair1524
        1597 1524 117 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1597 pair_query1524
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 54 52
        70 2 24 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 54 28 52
        51 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2064 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 54 30
        51 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3648
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 28 30
        70 2 6 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1597_1597 :
    rowColumnCheck integerGrams directData pair1597 1597 = true := by
  apply row_decoded_column integerGrams directData pair1597 pair1597
    1597 pair_query1597.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1597 pair1597
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1597 pair1597
      30 52 30 52 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1597.permutations pair_query1597.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1597 pair1597
        1597 1597 117 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1597 pair_query1597
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 52 52
        0 0 30 52 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 30 52
        117 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 52 30
        117 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3514 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 30 30
        0 0 52 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3514 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1597_1736 :
    rowColumnCheck integerGrams directData pair1597 1736 = true := by
  apply row_decoded_column integerGrams directData pair1597 pair1736
    1736 pair_query1736.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1597 pair1736
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1597 pair1736
      30 52 34 53 0
      0 0 0 0
      pair_query1597.permutations pair_query1736.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1597 pair1736
        1597 1736 117 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1597 pair_query1736
        holo_map117 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 53 52
        4 1 6 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 53 34 52
        113 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2063 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 53 30
        113 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3518 ordered_query3581
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 34 30
        4 1 28 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1136 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
