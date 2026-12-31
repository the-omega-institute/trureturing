/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch021
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch021.coefficient_1314_1397
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1314_1397 :
    rowColumnCheck integerGrams directData pair1314 1397 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1397
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1397
      23 49 25 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1314.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1397
        1314 1397 187 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 47 49
        136 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 25 49
        51 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 47 23
        51 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 25 23
        136 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1314_1439 :
    rowColumnCheck integerGrams directData pair1314 1439 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1439
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1439
      23 49 26 48 0
      0 0 0 0
      pair_query1314.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1439
        1314 1439 187 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 48 49
        128 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 26 49
        59 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 48 23
        59 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 26 23
        128 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1670 :
    rowColumnCheck integerGrams directData pair1314 1670 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1670
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1670
      23 49 32 54 0
      0 0 0 0
      pair_query1314.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1670
        1314 1670 187 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 54 49
        138 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 32 49
        49 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 54 23
        49 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 32 23
        138 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_1898 :
    rowColumnCheck integerGrams directData pair1314 1898 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair1898
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair1898
      23 49 39 65 0
      0 0 0 0
      pair_query1314.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair1898
        1314 1898 187 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 65 49
        171 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 39 49
        16 1 8 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 65 23
        16 1 22 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 39 23
        171 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1314_2039 :
    rowColumnCheck integerGrams directData pair1314 2039 = true := by
  apply row_decoded_column integerGrams directData pair1314 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1314 pair2039
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1314 pair2039
      23 49 45 59 0
      0 0 0 0
      pair_query1314.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1314 pair2039
        1314 2039 187 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1314 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 59 49
        1 1 8 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 45 49
        186 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 59 23
        186 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 45 23
        1 1 22 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0898 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_0250 :
    rowColumnCheck integerGrams directData pair1315 250 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair0250
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair0250
      23 50 3 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1315.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair0250
        1315 250 179 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 55 50
        162 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 3 50
        17 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 55 23
        17 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 3 23
        162 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1315_1139 :
    rowColumnCheck integerGrams directData pair1315 1139 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1139
      23 50 19 56 0
      0 0 0 0
      pair_query1315.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1139
        1315 1139 179 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 56 50
        160 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 19 50
        19 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 56 23
        19 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 19 23
        160 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3406 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1315 :
    rowColumnCheck integerGrams directData pair1315 1315 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1315
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1315
      23 50 23 50 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1315.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1315
        1315 1315 179 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 50 50
        0 0 23 50 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 23 50
        179 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 50 23
        179 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 23 23
        0 0 50 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3373 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1315_1357 :
    rowColumnCheck integerGrams directData pair1315 1357 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1357
      23 50 24 49 0
      0 0 0 0
      pair_query1315.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1357
        1315 1357 179 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 49 50
        8 1 5 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 24 50
        187 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 49 23
        187 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 24 23
        8 1 38 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1398 :
    rowColumnCheck integerGrams directData pair1315 1398 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1398
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1398
      23 50 25 48 0
      0 0 0 0
      pair_query1315.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1398
        1315 1398 179 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 48 50
        136 1 5 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 25 50
        59 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 48 23
        59 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3375 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 25 23
        136 1 38 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1438 :
    rowColumnCheck integerGrams directData pair1315 1438 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1438
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1438
      23 50 26 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1315.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1438
        1315 1438 179 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 47 50
        128 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 26 50
        51 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 47 23
        51 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3376 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 26 23
        128 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1315_1704 :
    rowColumnCheck integerGrams directData pair1315 1704 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1704
      23 50 33 54 0
      0 0 0 0
      pair_query1315.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1704
        1315 1704 179 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 54 50
        130 2 20 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 33 50
        49 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 54 23
        49 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3383 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 33 23
        130 2 6 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_1925 :
    rowColumnCheck integerGrams directData pair1315 1925 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair1925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair1925
      23 50 40 65 0
      0 0 0 0
      pair_query1315.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair1925
        1315 1925 179 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 65 50
        163 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 40 50
        16 1 8 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 65 23
        16 1 23 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 40 23
        163 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1315_2040 :
    rowColumnCheck integerGrams directData pair1315 2040 = true := by
  apply row_decoded_column integerGrams directData pair1315 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1315 pair2040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1315 pair2040
      23 50 45 60 0
      0 0 0 0
      pair_query1315.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1315 pair2040
        1315 2040 179 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1315 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 60 50
        1 1 8 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 45 50
        178 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 60 23
        178 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 45 23
        1 1 23 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0938 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_0313 :
    rowColumnCheck integerGrams directData pair1316 313 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair0313
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair0313
      23 51 4 55 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query1316.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair0313
        1316 313 55 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 55 51
        38 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 4 51
        17 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 55 23
        17 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 4 23
        38 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_1316_1186 :
    rowColumnCheck integerGrams directData pair1316 1186 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1186
      23 51 20 56 0
      0 0 0 0
      pair_query1316.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1186
        1316 1186 55 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 56 51
        36 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 20 51
        19 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 56 23
        19 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 20 23
        36 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1316_1316 :
    rowColumnCheck integerGrams directData pair1316 1316 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1316
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1316
      23 51 23 51 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query1316.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1316
        1316 1316 55 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 51 51
        0 0 23 51 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 23 51
        55 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 51 23
        55 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 23 23
        0 0 51 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3440 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_1316_1478 :
    rowColumnCheck integerGrams directData pair1316 1478 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1478
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1478
      23 51 27 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query1316.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1478
        1316 1478 55 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 47 51
        4 1 5 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 27 51
        51 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 47 23
        51 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 27 23
        4 1 18 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0735 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_1316_1523 :
    rowColumnCheck integerGrams directData pair1316 1523 = true := by
  apply row_decoded_column integerGrams directData pair1316 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1316 pair1523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1316 pair1523
      23 51 28 53 0
      0 0 0 0
      pair_query1316.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1316 pair1523
        1316 1523 55 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1316 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 53 51
        68 1 5 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 28 51
        115 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 53 23
        115 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 28 23
        68 1 28 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1135 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
