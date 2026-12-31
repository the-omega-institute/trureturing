/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch013.coefficient_1437_2139
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1437_2139 :
    rowColumnCheck integerGrams directData pair1437 2139 = true := by
  apply row_decoded_column integerGrams directData pair1437 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1437 pair2139
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1437 pair2139
      26 46 50 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1437.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1437 pair2139
        1437 2139 131 3 5 7 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1437 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 64 46
        51 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 64 50 46
        176 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1806 ordered_query3396
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 50 64 26
        176 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3132 ordered_query4314
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 50 26
        51 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1437_2193 :
    rowColumnCheck integerGrams directData pair1437 2193 = true := by
  apply row_decoded_column integerGrams directData pair1437 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1437 pair2193
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1437 pair2193
      26 46 54 60 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1437.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1437 pair2193
        1437 2193 131 3 5 8 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1437 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 54 60 46
        177 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1796 ordered_query4066
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 54 46
        50 2 4 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1802 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 60 26
        50 2 27 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3136 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 60 54 26
        177 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3142 ordered_query3644
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1438_0250 :
    rowColumnCheck integerGrams directData pair1438 250 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair0250
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair0250
      26 47 3 55 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1438.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair0250
        1438 250 179 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 55 47
        34 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 3 47
        145 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 55 26
        145 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 3 26
        34 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1438_1139 :
    rowColumnCheck integerGrams directData pair1438 1139 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1139
      26 47 19 56 0
      0 0 0 0
      pair_query1438.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1139
        1438 1139 179 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 56 47
        32 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 56 19 47
        147 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1798 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 56 26
        147 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query3778
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 19 26
        32 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1438_1315 :
    rowColumnCheck integerGrams directData pair1438 1315 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1315
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1315
      26 47 23 50 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1438.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1315
        1438 1315 179 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 50 47
        128 1 15 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 23 47
        51 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 50 26
        51 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 23 26
        128 1 8 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0325 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1438_1357 :
    rowColumnCheck integerGrams directData pair1438 1357 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1357
      26 47 24 49 0
      0 0 0 0
      pair_query1438.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1357
        1438 1357 179 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 49 47
        136 1 35 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 24 47
        59 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1791 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 49 26
        59 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 24 26
        136 1 8 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1438_1398 :
    rowColumnCheck integerGrams directData pair1438 1398 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1398
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1398
      26 47 25 48 0
      0 0 0 0
      pair_query1438.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1398
        1438 1398 179 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 48 47
        8 1 35 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 48 25 47
        187 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1790 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 48 26
        187 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3242
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 25 26
        8 1 8 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1438_1438 :
    rowColumnCheck integerGrams directData pair1438 1438 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1438
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1438
      26 47 26 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1438.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1438
        1438 1438 179 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 47 47
        0 0 26 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 47 26 47
        179 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1789 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 47 26
        179 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query3175
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 26 26
        0 0 47 26 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3175 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1438_1704 :
    rowColumnCheck integerGrams directData pair1438 1704 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1704
      26 47 33 54 0
      0 0 0 0
      pair_query1438.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1704
        1438 1704 179 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 54 47
        2 1 23 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 54 33 47
        177 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1796 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 54 26
        177 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query3644
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 33 26
        2 1 8 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1438_1925 :
    rowColumnCheck integerGrams directData pair1438 1925 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair1925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair1925
      26 47 40 65 0
      0 0 0 0
      pair_query1438.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair1925
        1438 1925 179 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 65 47
        35 2 4 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1782 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 40 47
        144 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 65 26
        144 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 40 26
        35 2 20 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1438_2040 :
    rowColumnCheck integerGrams directData pair1438 2040 = true := by
  apply row_decoded_column integerGrams directData pair1438 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1438 pair2040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1438 pair2040
      26 47 45 60 0
      0 0 0 0
      pair_query1438.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1438 pair2040
        1438 2040 179 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1438 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 60 47
        129 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 45 47
        50 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 60 26
        50 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 45 26
        129 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1439_0186 :
    rowColumnCheck integerGrams directData pair1439 186 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair0186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair0186
      26 48 2 55 0
      0 0 0 0
      pair_query1439.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair0186
        1439 186 187 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 55 48
        42 2 19 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 2 48
        145 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 55 26
        145 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 2 26
        42 2 6 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1439_1091 :
    rowColumnCheck integerGrams directData pair1439 1091 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1091
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1091
      26 48 18 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1439.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1091
        1439 1091 187 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 56 48
        40 2 23 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 56 18 48
        147 3 5 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1798 ordered_query1254
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 18 56 26
        147 3 10 13 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3234 ordered_query3778
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 18 26
        40 2 6 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3272 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1439_1314 :
    rowColumnCheck integerGrams directData pair1439 1314 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1314
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1314
      26 48 23 49 0
      0 0 0 0
      pair_query1439.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1314
        1439 1314 187 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 49 48
        128 1 15 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 23 48
        59 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1791 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 49 26
        59 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 23 26
        128 1 38 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1525 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1439_1358 :
    rowColumnCheck integerGrams directData pair1439 1358 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1358
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1358
      26 48 24 50 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1439.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1358
        1439 1358 187 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 50 48
        136 1 35 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 50 24 48
        51 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1792 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 50 26
        51 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3376
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 24 26
        136 1 28 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1439_1397 :
    rowColumnCheck integerGrams directData pair1439 1397 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1397
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1397
      26 48 25 47 0
      0 0 0 0
      pair_query1439.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1397
        1439 1397 187 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 47 48
        8 1 35 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 47 25 48
        179 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1789 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 47 26
        179 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query3175
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 25 26
        8 1 18 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0745 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1439_1439 :
    rowColumnCheck integerGrams directData pair1439 1439 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1439
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1439
      26 48 26 48 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1439.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1439
        1439 1439 187 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 48 48
        0 0 26 48 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1790 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 48 26 48
        187 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1790 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 48 26
        187 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3242
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 26 26
        0 0 48 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3242 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1439_1670 :
    rowColumnCheck integerGrams directData pair1439 1670 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1670
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1670
      26 48 32 54 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1439.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1670
        1439 1670 187 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 54 48
        10 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 54 32 48
        177 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1796 ordered_query2192
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 32 54 26
        177 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3248 ordered_query3644
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 32 26
        10 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1439_1898 :
    rowColumnCheck integerGrams directData pair1439 1898 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair1898
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair1898
      26 48 39 65 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1439.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair1898
        1439 1898 187 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 39 65 48
        43 3 4 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1781 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 39 48
        144 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 65 26
        144 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 39 26
        43 3 14 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query2639
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1439_2039 :
    rowColumnCheck integerGrams directData pair1439 2039 = true := by
  apply row_decoded_column integerGrams directData pair1439 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1439 pair2039
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1439 pair2039
      26 48 45 59 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1439.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1439 pair2039
        1439 2039 187 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1439 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 59 48
        129 2 6 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1787 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 59 45 48
        58 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1801 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 59 26
        58 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3979
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 45 26
        129 2 23 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3275 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
