/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch022
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch022.coefficient_1605_1640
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1605_1640 :
    rowColumnCheck integerGrams directData pair1605 1640 = true := by
  apply row_decoded_column integerGrams directData pair1605 pair1640
    1640 pair_query1640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1640
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1605 pair1640
      30 60 31 59 0
      0 0 0 0
      pair_query1605.permutations pair_query1640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1605 pair1640
        1605 1640 176 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1640
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 59 60
        8 1 6 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 31 60
        184 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2069 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 59 30
        184 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4051 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 31 30
        8 1 39 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1605_1674 :
    rowColumnCheck integerGrams directData pair1605 1674 = true := by
  apply row_decoded_column integerGrams directData pair1605 pair1674
    1674 pair_query1674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1674
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1605 pair1674
      30 60 32 58 0
      0 0 0 0
      pair_query1605.permutations pair_query1674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1605 pair1674
        1605 1674 176 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1674
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 58 60
        136 1 6 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 58 32 60
        56 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2068 ordered_query2204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 32 58 30
        56 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4052 ordered_query3916
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 32 30
        136 1 39 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1605_1707 :
    rowColumnCheck integerGrams directData pair1605 1707 = true := by
  apply row_decoded_column integerGrams directData pair1605 pair1707
    1707 pair_query1707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1707
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1605 pair1707
      30 60 33 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1605.permutations pair_query1707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1605 pair1707
        1605 1707 176 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1707
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 57 60
        128 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 33 60
        48 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 57 30
        48 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 33 30
        128 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1605_1916 :
    rowColumnCheck integerGrams directData pair1605 1916 = true := by
  apply row_decoded_column integerGrams directData pair1605 pair1916
    1916 pair_query1916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair1916
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1605 pair1916
      30 60 40 56 0
      0 0 0 0
      pair_query1605.permutations pair_query1916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1605 pair1916
        1605 1916 176 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1605 pair_query1916
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 40 56 60
        161 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2050 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 40 60
        17 1 9 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 56 30
        17 1 33 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 40 30
        161 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query2710
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1605_2051 :
    rowColumnCheck integerGrams directData pair1605 2051 = true := by
  apply row_decoded_column integerGrams directData pair1605 pair2051
    2051 pair_query2051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1605 pair2051
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1605 pair2051
      30 60 46 50 0
      0 0 0 0
      pair_query1605.permutations pair_query2051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1605 pair2051
        1605 2051 176 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1605 pair_query2051
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 50 60
        1 1 9 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 50 46 60
        177 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2060 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 50 30
        177 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query3380
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 46 30
        1 1 33 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1339 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_0324 :
    rowColumnCheck integerGrams directData pair1606 324 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair0324
    324 pair_query0324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair0324
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair0324
      30 61 4 66 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1606.permutations pair_query0324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair0324
        1606 324 52 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query0324
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 66 61
        36 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 4 61
        16 1 9 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 66 30
        16 1 14 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 4 30
        36 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1606_1195 :
    rowColumnCheck integerGrams directData pair1606 1195 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1195
    1195 pair_query1195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1195
      30 61 20 65 0
      0 0 0 0
      pair_query1606.permutations pair_query1195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1195
        1606 1195 52 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1195
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 65 61
        38 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 20 61
        18 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 65 30
        18 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 20 30
        38 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_1495 :
    rowColumnCheck integerGrams directData pair1606 1495 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1495
    1495 pair_query1495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1495
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1495
      30 61 27 64 0
      0 0 0 0
      pair_query1606.permutations pair_query1495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1495
        1606 1495 52 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1495
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 64 61
        6 2 24 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 27 61
        50 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 64 30
        50 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 27 30
        6 2 7 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_1606 :
    rowColumnCheck integerGrams directData pair1606 1606 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1606
    1606 pair_query1606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1606
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1606
      30 61 30 61 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1606.permutations pair_query1606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1606
        1606 1606 52 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1606
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 61 61
        0 0 30 61 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 61 30 61
        52 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2071 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 61 30
        52 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query4117
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 30 30
        0 0 61 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4117 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1606_1740 :
    rowColumnCheck integerGrams directData pair1606 1740 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1740
    1740 pair_query1740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1740
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1740
      30 61 34 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1606.permutations pair_query1740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1740
        1606 1740 52 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1740
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 57 61
        4 1 6 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 57 34 61
        48 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2067 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 57 30
        48 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3849
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 34 30
        4 1 19 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0776 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1606_1778 :
    rowColumnCheck integerGrams directData pair1606 1778 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1778
    1778 pair_query1778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1778
      30 61 35 63 0
      0 0 0 0
      pair_query1606.permutations pair_query1778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1778
        1606 1778 52 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1778
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 63 61
        68 1 6 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 63 35 61
        112 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2073 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 63 30
        112 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query4251
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 35 30
        68 1 29 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_1808 :
    rowColumnCheck integerGrams directData pair1606 1808 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1808
    1808 pair_query1808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1808
      30 61 36 62 0
      0 0 0 0
      pair_query1606.permutations pair_query1808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1808
        1606 1808 52 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1808
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 62 61
        64 1 6 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 36 61
        116 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2072 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 62 30
        116 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 36 30
        64 1 39 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_1942 :
    rowColumnCheck integerGrams directData pair1606 1942 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair1942
    1942 pair_query1942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair1942
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair1942
      30 61 41 56 0
      0 0 0 0
      pair_query1606.permutations pair_query1942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair1942
        1606 1942 52 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query1942
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 56 61
        37 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 41 61
        17 1 9 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 56 30
        17 1 34 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 41 30
        37 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4143 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1606_2052 :
    rowColumnCheck integerGrams directData pair1606 2052 = true := by
  apply row_decoded_column integerGrams directData pair1606 pair2052
    2052 pair_query2052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1606 pair2052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1606 pair2052
      30 61 46 51 0
      0 0 0 0
      pair_query1606.permutations pair_query2052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1606 pair2052
        1606 2052 52 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1606 pair_query2052
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 51 61
        1 1 9 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 46 61
        53 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 51 30
        53 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 46 30
        1 1 34 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1607_0566 :
    rowColumnCheck integerGrams directData pair1607 566 = true := by
  apply row_decoded_column integerGrams directData pair1607 pair0566
    566 pair_query0566.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair0566
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1607 pair0566
      30 62 8 66 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1607.permutations pair_query0566.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1607 pair0566
        1607 566 116 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1607 pair_query0566
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 66 62
        100 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 8 62
        16 1 9 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 66 30
        16 1 15 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 8 30
        100 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1607_1241 :
    rowColumnCheck integerGrams directData pair1607 1241 = true := by
  apply row_decoded_column integerGrams directData pair1607 pair1241
    1241 pair_query1241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1607 pair1241
      30 62 21 65 0
      0 0 0 0
      pair_query1607.permutations pair_query1241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1607 pair1241
        1607 1241 116 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1241
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 65 62
        102 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 21 62
        18 2 9 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 65 30
        18 2 15 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 21 30
        102 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1607_1534 :
    rowColumnCheck integerGrams directData pair1607 1534 = true := by
  apply row_decoded_column integerGrams directData pair1607 pair1534
    1534 pair_query1534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1607 pair1534
      30 62 28 64 0
      0 0 0 0
      pair_query1607.permutations pair_query1534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1607 pair1534
        1607 1534 116 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1534
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 64 62
        70 2 24 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 64 28 62
        50 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2074 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 64 30
        50 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query4318
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 28 30
        70 2 7 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1607_1607 :
    rowColumnCheck integerGrams directData pair1607 1607 = true := by
  apply row_decoded_column integerGrams directData pair1607 pair1607
    1607 pair_query1607.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1607
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1607 pair1607
      30 62 30 62 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1607.permutations pair_query1607.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1607 pair1607
        1607 1607 116 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1607
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 62 62
        0 0 30 62 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 30 62
        116 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2072 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 62 30
        116 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 30 30
        0 0 62 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4184 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1607_1746 :
    rowColumnCheck integerGrams directData pair1607 1746 = true := by
  apply row_decoded_column integerGrams directData pair1607 pair1746
    1746 pair_query1746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1607 pair1746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1607 pair1746
      30 62 34 63 0
      0 0 0 0
      pair_query1607.permutations pair_query1746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1607 pair1746
        1607 1746 116 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1607 pair_query1746
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 63 62
        4 1 6 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 63 34 62
        112 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2073 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 63 30
        112 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query4251
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 34 30
        4 1 29 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1176 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
